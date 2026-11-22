import EinsteinFull.StroockVaradhan.EllipticCover

/-!
# Krylov bounds near a ball for solutions of the global problem

Let the diffusion matrix agree on a ball with one whose martingale problem is uniquely solvable,
with a Krylov bound for all its solutions and a kernel of solutions with stopped moment bounds.
Then every solution of the global problem obeys a Krylov bound for functions vanishing outside
the half ball. The discounted occupation of the half ball splits at the first hitting time of the
half ball and at the subsequent exit from the ball: up to the exit the path follows the local
problem, whose Krylov bound applies; after the exit, the restarted conditioned law is again a
solution, whose occupation is at most the supremum over all solutions, discounted by the Laplace
transform of the exit time, which is less than one by the moment bounds. This is the standard
localization of Krylov's estimate; it is used here in place of the Cameron–Martin–Girsanov
transformation by which Stroock and Varadhan treat measurable drifts.
-/

open MeasureTheory Filter Set Topology Metric ProbabilityTheory
open MarkovProcess.ContinuousPath
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-! ### Mixtures of solutions -/

/-- The mixture of the laws of a kernel against an initial law. -/
noncomputable def mixLaw (ν : Measure (Vec d)) (κ : Kernel (Vec d) (Path d)) :
    Measure (Path d) :=
  (ν ⊗ₘ κ).map Prod.snd

theorem integral_mixLaw {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    {κ : Kernel (Vec d) (Path d)} [IsMarkovKernel κ] {f : Path d → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ η, |f η| ≤ B) :
    ∫ η, f η ∂(mixLaw ν κ) = ∫ y, ∫ η, f η ∂(κ y) ∂ν := by
  rw [mixLaw, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  exact Measure.integral_compProd (f := fun q => f q.2)
    (Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable B
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB _))

/-- A mixture of solutions from points is a solution with the mixing law as initial law. -/
theorem solvesMPLaw_mixLaw {L : (Vec d → ℝ) → Vec d → ℝ} (hL : BoundedOnTests L)
    {κ : Kernel (Vec d) (Path d)} [IsMarkovKernel κ]
    (hκ : ∀ y, SolvesMPLaw L (Measure.dirac y) (κ y)) (ν : Measure (Vec d))
    [IsProbabilityMeasure ν] : SolvesMPLaw L ν (mixLaw ν κ) := by
  have hprob : IsProbabilityMeasure (mixLaw ν κ) :=
    ⟨by rw [mixLaw, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  refine ⟨hprob, ?_, fun f hf hc s t hst B hB => ?_⟩
  · ext E hE
    have hm0 := measurable_pathPosition (d := d) 0
    rw [Measure.map_apply hm0 hE, mixLaw, Measure.map_apply measurable_snd (hm0 hE),
      Measure.compProd_apply (measurable_snd (hm0 hE))]
    have hpt : ∀ y, κ y (Prod.mk y ⁻¹' (Prod.snd ⁻¹' (pathPosition 0 ⁻¹' E))) =
        E.indicator 1 y := by
      intro y
      have h1 := congrArg (fun m : Measure (Vec d) => m E) (hκ y).2.1
      simp only [Measure.map_apply hm0 hE, Measure.dirac_apply' _ hE] at h1
      exact h1
    simp_rw [hpt]
    rw [lintegral_indicator_one hE]
  · obtain ⟨hLm, CL, hCL⟩ := hL f hf hc
    obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hc
    have hCf' : ∀ y, |f y| ≤ Cf := fun y => by simpa only [Real.norm_eq_abs] using hCf y
    have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
    have hmeas := measurable_compensatedTest hf.continuous hLm
    have hFm : Measurable (B.indicator fun η => compensatedTest L f t η -
        compensatedTest L f s η) := ((hmeas t).sub (hmeas s)).indicator hBm
    have hFb : ∀ η, |B.indicator (fun η => compensatedTest L f t η - compensatedTest L f s η) η|
        ≤ (Cf + Cf + CL * t) + (Cf + Cf + CL * s) := fun η => by
      by_cases hη : η ∈ B
      · rw [indicator_of_mem hη]
        exact (abs_sub _ _).trans (add_le_add (abs_compensatedTest_le hCf' hCL t η)
          (abs_compensatedTest_le hCf' hCL s η))
      · rw [indicator_of_notMem hη, abs_zero]
        have h1 := abs_compensatedTest_le hCf' hCL t η
        have h2 := abs_compensatedTest_le hCf' hCL s η
        have h3 := abs_nonneg (compensatedTest L f t η)
        have h4 := abs_nonneg (compensatedTest L f s η)
        linarith
    rw [← integral_indicator hBm, integral_mixLaw hFm hFb]
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
    rw [integral_indicator hBm]
    exact (hκ y).2.2 f hf hc s t hst B hB

/-! ### Discounted occupations along paths -/

theorem measurable_occFun {lam : ℝ} {F : Vec d → ℝ} (hF : Measurable F) :
    Measurable (occFun (d := d) lam F) := by
  have hm : Measurable fun q : Path d × ℝ => Real.exp (-lam * q.2) * F (q.1 q.2.toNNReal) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable).mul
      (hF.comp ((ContinuousEval.continuous_eval (F := Path d)).comp (continuous_fst.prodMk
        (continuous_real_toNNReal.comp continuous_snd))).measurable)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

/-- The occupation functional is the integral of the discounted occupation, for bounded
measurable functions. -/
theorem occ_eq_integral_occFun' {lam : ℝ} (hlam : 0 < lam) {F : Vec d → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ y, |F y| ≤ C) (P : Measure (Path d)) [IsFiniteMeasure P] :
    occ P lam F = ∫ γ, occFun lam F γ ∂P := by
  have hm : Measurable fun q : ℝ × Path d => Real.exp (-lam * q.1) * F (q.2 q.1.toNNReal) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable).mul
      (hF.comp measurable_eval_toNNReal)
  have hint : Integrable (fun q : ℝ × Path d => Real.exp (-lam * q.1) * F (q.2 q.1.toNNReal))
      ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    refine (((exp_neg_integrableOn_Ioi 0 hlam).const_mul C).comp_fst P).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  unfold occ occFun
  simp_rw [← integral_const_mul]
  exact integral_integral_swap
    (f := fun (t : ℝ) (γ : Path d) => Real.exp (-lam * t) * F (γ t.toNNReal)) hint

theorem occFun_nonneg {lam : ℝ} {F : Vec d → ℝ} (hF0 : ∀ y, 0 ≤ F y) (γ : Path d) :
    0 ≤ occFun lam F γ :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (Real.exp_pos _).le (hF0 _)

/-- The discounted occupation splits at a time `T` into the part before `T` and the discounted
occupation of the restarted path. -/
theorem occFun_split {lam : ℝ} (hlam : 0 < lam) {F : Vec d → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ y, |F y| ≤ C) (T : ℝ≥0) (γ : Path d) :
    occFun lam F γ = (∫ t in Ioc (0 : ℝ) T, Real.exp (-lam * t) * F (γ t.toNNReal)) +
      Real.exp (-lam * T) * occFun lam F (restartPath T γ) := by
  have hg : ∀ γ' : Path d, IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * F (γ' t.toNNReal))
      (Ioi 0) := fun γ' => by
    refine ((exp_neg_integrableOn_Ioi 0 hlam).const_mul C).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
        (hF.comp (γ'.continuous.comp continuous_real_toNNReal).measurable)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  have hT0 : (0 : ℝ) ≤ T := T.2
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) (T : ℝ) ∪ Ioi (T : ℝ) := (Ioc_union_Ioi_eq_Ioi hT0).symm
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (T : ℝ)
  have htr := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (T : ℝ))
    (fun t : ℝ => Real.exp (-lam * t) * F (γ t.toNNReal)) (Ioi (T : ℝ))
  have hpre : (fun u : ℝ => u + T) ⁻¹' Ioi (T : ℝ) = Ioi 0 := by
    ext u
    simp
  rw [hpre] at htr
  have key : ∫ t in Ioi (T : ℝ), Real.exp (-lam * t) * F (γ t.toNNReal) =
      Real.exp (-lam * T) * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        F (restartPath T γ t.toNNReal) := by
    rw [← htr, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun u hu => ?_
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
    simp only [restartPath_apply]
    rw [show (u + T).toNNReal = T + u.toNNReal by
        rw [Real.toNNReal_add hu0 hT0, Real.toNNReal_coe, add_comm],
      show -lam * (u + T) = -lam * T + -lam * u by ring, Real.exp_add, mul_assoc]
  have hL : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * F (γ t.toNNReal) =
      (∫ t in Ioc (0 : ℝ) T, Real.exp (-lam * t) * F (γ t.toNNReal)) +
        ∫ t in Ioi (T : ℝ), Real.exp (-lam * t) * F (γ t.toNNReal) := by
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hg γ).mono_set Ioc_subset_Ioi_self) ((hg γ).mono_set (Ioi_subset_Ioi hT0))]
  unfold occFun
  rw [hL, key]

/-! ### Weighted restarts -/

/-- A nonnegative functional of the path restarted at a bounded stopping time, weighted by a
`[0, 1]`-valued weight decided at the stopping time and vanishing off an event `S`, integrates
to at most the integral of the weight times a bound for the restarted conditioned laws on
sub-events of `S`. -/
theorem integral_weight_mul_restart_le {P : Measure (Path d)} [IsProbabilityMeasure P] {σ : Path d → ℝ≥0}
    (hσ : IsStoppingTime (pathFiltration d) fun ω => (σ ω : WithTop ℝ≥0))
    {w : Path d → ℝ} (hw : Measurable[hσ.measurableSpace] w) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∀ ω, w ω ≤ 1) {Φ : Path d → ℝ} (hΦ : Measurable Φ) (hΦ0 : ∀ η, 0 ≤ Φ η) {K : ℝ}
    (hΦK : ∀ η, Φ η ≤ K) {S : Set (Path d)} (hwS : ∀ ω ∉ S, w ω = 0) {Θ : ℝ} (hΘ0 : 0 ≤ Θ)
    (hΘ : ∀ B : Set (Path d), MeasurableSet[hσ.measurableSpace] B → B ⊆ S → P B ≠ 0 →
      ∫ η, Φ η ∂(stopRestart P B σ) ≤ Θ) :
    ∫ ω, w ω * Φ (restartPath (σ ω) ω) ∂P ≤ (∫ ω, w ω ∂P) * Θ := by
  have hσm := measurable_of_isStoppingTime_path hσ
  have hθ := measurable_restartPath_random hσm
  have hwm : Measurable w := hw.mono (hσ.measurableSpace_le) le_rfl
  have hK0 : 0 ≤ K := (hΦ0 0).trans (hΦK 0)
  -- the layer-cake representation of the weight
  have hlayer : ∀ ω, w ω = ∫ s in Ioc (0 : ℝ) 1,
      ({p : ℝ × Path d | p.1 < w p.2}).indicator (fun _ => (1 : ℝ)) (s, ω) := by
    intro ω
    show w ω = ∫ s in Ioc (0 : ℝ) 1, (Iio (w ω)).indicator (fun _ => (1 : ℝ)) s
    have hset : Ioc (0 : ℝ) 1 ∩ Iio (w ω) = Ioo 0 (w ω) := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.le.trans (hw1 ω)⟩, h2⟩
    rw [setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one, hset,
      measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hw0 ω)]
  have hjoint : Measurable fun q : ℝ × Path d =>
      ({p : ℝ × Path d | p.1 < w p.2}).indicator (fun _ => (1 : ℝ)) q * Φ (restartPath (σ q.2) q.2) :=
    (measurable_const.indicator (measurableSet_lt measurable_fst (hwm.comp measurable_snd))).mul
      (hΦ.comp (hθ.comp measurable_snd))
  have hint : Integrable (Function.uncurry fun (s : ℝ) (ω : Path d) =>
      ({p : ℝ × Path d | p.1 < w p.2}).indicator (fun _ => (1 : ℝ)) (s, ω) *
        Φ (restartPath (σ ω) ω)) ((volume.restrict (Ioc (0 : ℝ) 1)).prod P) := by
    refine Integrable.of_bound hjoint.aestronglyMeasurable K (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hq : q.1 < w q.2
    · rw [indicator_of_mem (show q ∈ {p : ℝ × Path d | p.1 < w p.2} from hq), abs_one, one_mul,
        abs_of_nonneg (hΦ0 _)]
      exact hΦK _
    · rw [indicator_of_notMem (show q ∉ {p : ℝ × Path d | p.1 < w p.2} from hq), abs_zero,
        zero_mul]
      exact hK0
  -- each level
  have hlevel : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ ω, ({p : ℝ × Path d | p.1 < w p.2}).indicator
      (fun _ => (1 : ℝ)) (s, ω) * Φ (restartPath (σ ω) ω) ∂P ≤
        (P {ω | s < w ω}).toReal * Θ := by
    intro s hs
    set B := {ω : Path d | s < w ω} with hBdef
    have hBσ : MeasurableSet[hσ.measurableSpace] B := measurableSet_lt measurable_const hw
    have hBm : MeasurableSet B := hσ.measurableSpace_le _ hBσ
    have hBS : B ⊆ S := fun ω hω => by
      by_contra hωS
      have := hwS ω hωS
      have h2 : s < w ω := hω
      linarith [hs.1]
    have heq : (fun ω => ({p : ℝ × Path d | p.1 < w p.2}).indicator (fun _ => (1 : ℝ)) (s, ω) *
        Φ (restartPath (σ ω) ω)) = B.indicator fun ω => Φ (restartPath (σ ω) ω) := by
      funext ω
      by_cases hω : ω ∈ B
      · rw [indicator_of_mem (show (s, ω) ∈ {p : ℝ × Path d | p.1 < w p.2} from hω),
          indicator_of_mem hω, one_mul]
      · rw [indicator_of_notMem (show (s, ω) ∉ {p : ℝ × Path d | p.1 < w p.2} from hω),
          indicator_of_notMem hω, zero_mul]
    rw [heq, integral_indicator hBm]
    by_cases h0 : P B = 0
    · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure, h0, ENNReal.toReal_zero,
        zero_mul]
    · have hrel : ∫ η, Φ η ∂(stopRestart P B σ) =
          (P B).toReal⁻¹ * ∫ ω in B, Φ (restartPath (σ ω) ω) ∂P := by
        rw [stopRestart, integral_smul_measure, integral_map hθ.aemeasurable
          hΦ.aestronglyMeasurable, ENNReal.toReal_inv, smul_eq_mul]
      have hpos : 0 < (P B).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
      have hb := hΘ B hBσ hBS h0
      rw [hrel] at hb
      have := (inv_mul_le_iff₀ hpos).mp hb
      linarith
  calc ∫ ω, w ω * Φ (restartPath (σ ω) ω) ∂P
      = ∫ ω, (∫ s in Ioc (0 : ℝ) 1, ({p : ℝ × Path d | p.1 < w p.2}).indicator
          (fun _ => (1 : ℝ)) (s, ω) * Φ (restartPath (σ ω) ω)) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only
        rw [integral_mul_const, hlayer ω]
    _ = ∫ s in Ioc (0 : ℝ) 1, (∫ ω, ({p : ℝ × Path d | p.1 < w p.2}).indicator
          (fun _ => (1 : ℝ)) (s, ω) * Φ (restartPath (σ ω) ω) ∂P) :=
        (integral_integral_swap hint).symm
    _ ≤ ∫ s in Ioc (0 : ℝ) 1, (P {ω | s < w ω}).toReal * Θ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc hlevel
        · exact hint.integral_prod_left
        · refine (integrable_const Θ).mono' ?_ (Eventually.of_forall fun s => ?_)
          · exact ((measurable_measure_prodMk_left
              (measurableSet_lt measurable_fst (hwm.comp measurable_snd))).ennreal_toReal.mul
              measurable_const).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
              abs_of_nonneg hΘ0]
            exact mul_le_of_le_one_left hΘ0 (by
              rw [← measureReal_def]; exact measureReal_le_one)
    _ = (∫ ω, w ω ∂P) * Θ := by
        rw [integral_mul_const]
        congr 1
        have hm2 : Measurable fun q : ℝ × Path d =>
            ({p : ℝ × Path d | p.1 < w p.2}).indicator (fun _ => (1 : ℝ)) q :=
          measurable_const.indicator (measurableSet_lt measurable_fst (hwm.comp measurable_snd))
        have hint2 : Integrable (Function.uncurry fun (s : ℝ) (ω : Path d) =>
            ({p : ℝ × Path d | p.1 < w p.2}).indicator (fun _ => (1 : ℝ)) (s, ω))
            ((volume.restrict (Ioc (0 : ℝ) 1)).prod P) := by
          refine Integrable.of_bound hm2.aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
          simp only [Function.uncurry]
          by_cases hq : q.1 < w q.2
          · rw [indicator_of_mem (show q ∈ {p : ℝ × Path d | p.1 < w p.2} from hq), norm_one]
          · rw [indicator_of_notMem (show q ∉ {p : ℝ × Path d | p.1 < w p.2} from hq),
              norm_zero]
            exact zero_le_one
        calc ∫ s in Ioc (0 : ℝ) 1, (P {ω | s < w ω}).toReal
            = ∫ s in Ioc (0 : ℝ) 1, (∫ ω, ({p : ℝ × Path d | p.1 < w p.2}).indicator
                (fun _ => (1 : ℝ)) (s, ω) ∂P) := by
              refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
              have hBm : MeasurableSet {ω : Path d | s < w ω} := measurableSet_lt measurable_const hwm
              show (P {ω | s < w ω}).toReal =
                ∫ ω, ({ω : Path d | s < w ω}).indicator (fun _ => (1 : ℝ)) ω ∂P
              rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one,
                measureReal_def]
          _ = ∫ ω, (∫ s in Ioc (0 : ℝ) 1, ({p : ℝ × Path d | p.1 < w p.2}).indicator
                (fun _ => (1 : ℝ)) (s, ω)) ∂P := integral_integral_swap hint2
          _ = ∫ ω, w ω ∂P := by
              refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
              exact (hlayer ω).symm

/-! ### The exit time from a ball -/

theorem exitTime_eq_of_exitTimeTrunc_lt {V : Set (Vec d)} {N : ℝ≥0} {ω : Path d}
    (h : exitTimeTrunc V N ω < N) :
    exitTime V ω = ((exitTimeTrunc V N ω : ℝ≥0) : ℝ≥0∞) := by
  have hcoe := coe_exitTimeTrunc V N ω
  rcases min_choice (exitTimeTop V ω) (N : WithTop ℝ≥0) with hm | hm
  · rw [hm] at hcoe
    exact hcoe.symm
  · rw [hm] at hcoe
    exact absurd (WithTop.coe_injective hcoe) (ne_of_lt h)

theorem notMem_at_exitTimeTrunc {V : Set (Vec d)} (hV : IsOpen V) {N : ℝ≥0} {ω : Path d}
    (h : exitTimeTrunc V N ω < N) : ω (exitTimeTrunc V N ω) ∉ V := by
  have he := exitTime_eq_of_exitTimeTrunc_lt h
  have hfin : exitTime V ω ≠ ⊤ := by rw [he]; exact ENNReal.coe_ne_top
  have h2 := notMem_at_exitTime hV hfin
  rwa [he, ENNReal.toNNReal_coe] at h2

theorem isKolmogorovProcess_stopPath {Q : Measure (Path d)} {C : ℝ≥0 → ℝ}
    (hC0 : ∀ T, 0 ≤ C T)
    (hC : ∀ T a b : ℝ≥0, ∫⁻ η, edist (η (min a T)) (η (min b T)) ^ (4 : ℝ) ∂Q ≤
      ENNReal.ofReal (C T * dist a b ^ 2)) (T : ℝ≥0) :
    IsKolmogorovProcess (fun (t : ℝ≥0) (η : Path d) => η t) (Q.map (stopPath T)) 4 2
      (Real.toNNReal (C T)) := by
  have hS := (continuous_stopPath (d := d) T).measurable
  exact {
    measurablePair := fun s t =>
      ((continuous_eval_const s).prodMk (continuous_eval_const t)).borel_measurable
    kolmogorovCondition := fun s t => by
      have hc : Measurable fun η : Path d => edist (η s) (η t) ^ (4 : ℝ) :=
        ((continuous_eval_const s).edist (continuous_eval_const t)).measurable.pow_const _
      rw [lintegral_map hc hS]
      simp only [stopPath_apply]
      refine (hC T s t).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (hC0 T), edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg
        (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rfl
    p_pos := by norm_num
    q_pos := by norm_num }

/-- The Laplace transform of the exit time from a ball, for laws started in the half ball with
uniform stopped fourth-moment bounds, is uniformly less than one. -/
theorem exists_exit_laplace_le {C : ℝ≥0 → ℝ} (hC0 : ∀ T, 0 ≤ C T) {r : ℝ} (hr : 0 < r)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ q : ℝ, q < 1 ∧ ∀ (c : Vec d) (N : ℝ≥0), 1 ≤ N → ∀ (Q : Measure (Path d)),
      IsProbabilityMeasure Q →
      (∀ T a b : ℝ≥0, ∫⁻ η, edist (η (min a T)) (η (min b T)) ^ (4 : ℝ) ∂Q ≤
        ENNReal.ofReal (C T * dist a b ^ 2)) →
      Q {η | η 0 ∉ closedBall c (r / 2)} = 0 →
        ∫ η, Real.exp (-lam * exitTimeTrunc (ball c r) N η) ∂Q ≤ q := by
  obtain ⟨δ, hδ, hbound⟩ := MarkovProcess.ContinuousPath.exists_measure_compl_modulusSet_le
    (alpha := Vec d) (p := 4) (q := 2) (M := Real.toNNReal (C 1))
    (gamma := 1 / 8) (by norm_num) (by norm_num) (by norm_num) 1
    (r := ENNReal.ofReal (r / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
    (eps := 1 / 2) (by norm_num)
  set δ' : ℝ≥0 := (min δ 1).toNNReal with hδ'
  have hmin_ne : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδ'coe : (δ' : ℝ≥0∞) = min δ 1 := ENNReal.coe_toNNReal hmin_ne
  have hδ'pos : 0 < δ' := by
    rw [hδ', ENNReal.toNNReal_pos_iff]
    exact ⟨lt_min hδ one_pos, lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top⟩
  have hδ'le : (δ' : ℝ≥0∞) ≤ δ := hδ'coe ▸ min_le_left _ _
  have hδ'1 : δ' ≤ 1 := by
    have h := hδ'coe ▸ (min_le_right δ 1)
    exact_mod_cast h
  set e := Real.exp (-lam * δ') with he
  have he1 : e < 1 := by
    rw [he, ← Real.exp_zero]
    refine Real.exp_lt_exp.mpr ?_
    have : (0 : ℝ) < δ' := hδ'pos
    nlinarith
  have he0 : 0 < e := Real.exp_pos _
  refine ⟨(1 + e) / 2, by linarith, fun c N hN Q hQ hmom hstart => ?_⟩
  set τ := exitTimeTrunc (ball c r) N with hτ
  have hτm := measurable_exitTimeTrunc (d := d) isOpen_ball (V := ball c r) N
  set G : Set (Path d) := stopPath 1 ⁻¹' modulusSet 1 δ (ENNReal.ofReal (r / 4)) ∩
    {η | η 0 ∈ closedBall c (r / 2)} with hGdef
  have hS1 := (continuous_stopPath (d := d) 1).measurable
  have hmod := (isClosed_modulusSet (alpha := Vec d) 1 δ (ENNReal.ofReal (r / 4))).measurableSet
  have hstartm : MeasurableSet {η : Path d | η 0 ∈ closedBall c (r / 2)} :=
    (continuous_eval_const (0 : ℝ≥0)).measurable measurableSet_closedBall
  have hGm : MeasurableSet G := (hS1 hmod).inter hstartm
  have hGc : Q Gᶜ ≤ 1 / 2 := by
    have hsub : Gᶜ ⊆ (stopPath 1 ⁻¹' modulusSet 1 δ (ENNReal.ofReal (r / 4)))ᶜ ∪
        {η | η 0 ∉ closedBall c (r / 2)} := by
      intro η hη
      rw [hGdef, compl_inter] at hη
      exact hη
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hstart, add_zero, ← preimage_compl, ← Measure.map_apply hS1 hmod.compl]
    exact hbound _ (isKolmogorovProcess_stopPath hC0 hmom 1)
  -- on `G`, the exit time is at least `δ'`
  have hGτ : ∀ η ∈ G, δ' ≤ τ η := by
    intro η hη
    by_contra hlt
    push Not at hlt
    have hτN : τ η < N := lt_of_lt_of_le hlt (hδ'1.trans hN)
    have hout := notMem_at_exitTimeTrunc isOpen_ball hτN
    apply hout
    have hτ1 : τ η ≤ 1 := hlt.le.trans hδ'1
    have hedist : edist (0 : ℝ≥0) (τ η) ≤ δ := by
      refine le_trans ?_ hδ'le
      rw [edist_comm, edist_dist, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
        abs_of_nonneg (NNReal.coe_nonneg _)]
      have : ((τ η : ℝ≥0) : ℝ) ≤ δ' := by exact_mod_cast hlt.le
      calc ENNReal.ofReal (τ η) ≤ ENNReal.ofReal δ' := ENNReal.ofReal_le_ofReal this
        _ = (δ' : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    have h1 := hη.1 0 (τ η) zero_le_one hτ1 hedist
    simp only [stopPath_apply, min_eq_left (zero_le_one' ℝ≥0), min_eq_left hτ1] at h1
    rw [edist_dist] at h1
    have h2 : dist (η 0) (η (τ η)) ≤ r / 4 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have h3 : dist (η 0) c ≤ r / 2 := hη.2
    rw [mem_ball]
    calc dist (η (τ η)) c ≤ dist (η (τ η)) (η 0) + dist (η 0) c := dist_triangle _ _ _
      _ ≤ r / 4 + r / 2 := add_le_add (by rw [dist_comm]; exact h2) h3
      _ < r := by linarith
  have hpt : ∀ η, Real.exp (-lam * τ η) ≤ G.indicator (fun _ => e) η +
      Gᶜ.indicator (fun _ => (1 : ℝ)) η := by
    intro η
    by_cases hη : η ∈ G
    · rw [indicator_of_mem hη, indicator_of_notMem (show η ∉ Gᶜ from fun h => h hη), add_zero, he]
      refine Real.exp_le_exp.mpr ?_
      have : (δ' : ℝ) ≤ τ η := by exact_mod_cast hGτ η hη
      nlinarith
    · rw [indicator_of_notMem hη, indicator_of_mem (show η ∈ Gᶜ from hη), zero_add]
      refine Real.exp_le_one_iff.mpr ?_
      have : (0 : ℝ) ≤ τ η := NNReal.coe_nonneg _
      nlinarith
  have hint1 : Integrable (fun η => Real.exp (-lam * τ η)) Q :=
    Integrable.of_bound ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp hτm)))).aestronglyMeasurable 1
      (Eventually.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have : (0 : ℝ) ≤ τ η := NNReal.coe_nonneg _
        nlinarith)
  have hint2 : Integrable (fun η => G.indicator (fun _ => e) η +
      Gᶜ.indicator (fun _ => (1 : ℝ)) η) Q :=
    ((integrable_const e).indicator hGm).add ((integrable_const 1).indicator hGm.compl)
  have hQG : Q.real G = 1 - Q.real Gᶜ := by
    rw [measureReal_compl hGm, probReal_univ]
    ring
  have hQGc : Q.real Gᶜ ≤ 1 / 2 := by
    rw [measureReal_def]
    have := ENNReal.toReal_mono (by norm_num) hGc
    simpa using this
  calc ∫ η, Real.exp (-lam * τ η) ∂Q
      ≤ ∫ η, (G.indicator (fun _ => e) η + Gᶜ.indicator (fun _ => (1 : ℝ)) η) ∂Q :=
        integral_mono hint1 hint2 hpt
    _ = e * Q.real G + Q.real Gᶜ := by
        rw [integral_add ((integrable_const e).indicator hGm)
          ((integrable_const 1).indicator hGm.compl), integral_indicator hGm,
          integral_indicator hGm.compl, setIntegral_const, setIntegral_const, smul_eq_mul,
          smul_eq_mul, mul_one, mul_comm]
    _ ≤ (1 + e) / 2 := by
        rw [hQG]
        nlinarith [measureReal_nonneg (μ := Q) (s := Gᶜ)]

end EinsteinFull.StroockVaradhan
