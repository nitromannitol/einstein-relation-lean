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

/-! ### The Krylov bound near a ball -/

theorem measurable_stoppingTime_past {σ : Path d → ℝ≥0}
    (hσ : IsStoppingTime (pathFiltration d) fun ω => (σ ω : WithTop ℝ≥0)) :
    Measurable[hσ.measurableSpace] σ := by
  let _ : MeasurableSpace (Path d) := hσ.measurableSpace
  refine measurable_of_Iic fun s => ?_
  have h := hσ.measurableSet_le' s
  have heq : σ ⁻¹' Iic s = {ω | ((σ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, WithTop.coe_le_coe]
  rw [heq]
  exact h

theorem occ_nonneg' {P : Measure (Path d)} {lam : ℝ} {F : Vec d → ℝ} (hF0 : ∀ y, 0 ≤ F y) :
    0 ≤ occ P lam F :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => hF0 _)

/-- Solutions of the global problem obey a Krylov bound for nonnegative functions vanishing
outside the half ball. -/
theorem occ_le_near_ball {A A' : Vec d → Mat d} {β : Vec d → Vec d} {M : ℝ}
    (hglob : BddCoef A β M) (hloc : BddCoef A' β M) {c : Vec d} {r : ℝ} (hr : 0 < r)
    (hagree : ∀ y ∈ closure (ball c r), A' y = A y) {κ : Kernel (Vec d) (Path d)}
    [IsMarkovKernel κ]
    (hκ : ∀ y, SolvesMPLaw (External.Draft.svGenerator A' β) (Measure.dirac y) (κ y))
    (huniq : ∀ {μ : Measure (Vec d)} {P Q : Measure (Path d)},
      SolvesMPLaw (External.Draft.svGenerator A' β) μ P →
      SolvesMPLaw (External.Draft.svGenerator A' β) μ Q → P = Q)
    {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} {C : ℝ}
    (hkry : ∀ {μ : Measure (Vec d)} {P : Measure (Path d)},
      SolvesMPLaw (External.Draft.svGenerator A' β) μ P →
      ∀ {F : Vec d → ℝ}, Measurable F → (∃ B, ∀ y, |F y| ≤ B) → HasCompactSupport F →
        |occ P lam F| ≤ C * (eLpNorm F p volume).toReal)
    {N : ℝ≥0} {q : ℝ} (hqN : q + Real.exp (-lam * N) < 1)
    (hexit : ∀ y ∈ closedBall c (r / 2),
      ∫ η, Real.exp (-lam * exitTimeTrunc (ball c r) N η) ∂(κ y) ≤ q)
    {μ : Measure (Vec d)} {P : Measure (Path d)}
    (hP : SolvesMPLaw (External.Draft.svGenerator A β) μ P)
    {F : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) {B : ℝ} (hFB : ∀ y, F y ≤ B)
    (hFc : ∀ y ∉ closedBall c (r / 2), F y = 0) :
    occ P lam F ≤ C * (eLpNorm F p volume).toReal / (1 - (q + Real.exp (-lam * N))) := by
  set L := External.Draft.svGenerator A β with hLdef
  set W := closedBall c (r / 2) with hWdef
  set K := q + Real.exp (-lam * N) with hKdef
  set Fp := (eLpNorm F p volume).toReal with hFpdef
  have hFabs : ∀ y, |F y| ≤ B := fun y => by rw [abs_of_nonneg (hF0 y)]; exact hFB y
  have hFcs : HasCompactSupport F := HasCompactSupport.intro (isCompact_closedBall c (r / 2)) hFc
  have hB0 : 0 ≤ B := (hF0 0).trans (hFB 0)
  have hL := boundedOnTests_of_bddCoef hglob
  set Sv : Set ℝ := {x | ∃ (μ' : Measure (Vec d)) (P' : Measure (Path d)),
    SolvesMPLaw L μ' P' ∧ x = occ P' lam F} with hSv
  have hSvbdd : BddAbove Sv := ⟨B / lam, by
    rintro _ ⟨μ', P', hP', rfl⟩
    have := hP'.1
    exact (le_abs_self _).trans (abs_occ_le hFabs hlam)⟩
  set Θ := sSup Sv with hΘdef
  have hmem : ∀ {μ' : Measure (Vec d)} {P' : Measure (Path d)}, SolvesMPLaw L μ' P' →
      occ P' lam F ≤ Θ := fun hP' => le_csSup hSvbdd ⟨_, _, hP', rfl⟩
  have hΘ0 : 0 ≤ Θ := (occ_nonneg' hF0).trans (hmem hP)
  have hoccb : ∀ γ : Path d, occFun lam F γ ≤ B / lam := fun γ =>
    (le_abs_self _).trans (abs_occFun_le hlam hFabs γ)
  have hKFp : 0 ≤ C * Fp := by
    have := hkry (μ := Measure.dirac 0) (P := κ 0) (hκ 0) hF ⟨B, hFabs⟩ hFcs
    have := abs_nonneg (occ (κ 0) lam F)
    linarith
  -- Step 1: laws started in the half ball
  have hstep1 : ∀ {ν : Measure (Vec d)} {Q : Measure (Path d)}, SolvesMPLaw L ν Q →
      Q {η | η 0 ∉ W} = 0 → occ Q lam F ≤ C * Fp + q * Θ := by
    intro ν Q hQ hW
    have := hQ.1
    set τ := exitTimeTrunc (ball c r) N with hτdef
    have hτst := isStoppingTime_exitTimeTrunc_path (V := ball c r) isOpen_ball N
    have hτm := measurable_exitTimeTrunc (d := d) isOpen_ball (V := ball c r) N
    have hθ := measurable_restartPath_random hτm
    have hstopm := measurable_stopAt_exitTimeTrunc (d := d) isOpen_ball (V := ball c r) N
    set R := concatLaw (V := ball c r) isOpen_ball N Q κ with hRdef
    have hR := solvesMPLaw_concatLaw hglob hloc isOpen_ball hagree N hκ hQ
    have := isProbabilityMeasure_concatLaw (V := ball c r) isOpen_ball N (P := Q) (κ := κ)
    have hstoplaw := map_stopAt_concatLaw (V := ball c r) isOpen_ball N (P := Q) (κ := κ)
    have hτstop : ∀ ω, τ (stopAt (τ ω) ω) = τ ω := fun ω =>
      exitTimeTrunc_eq_of_eqOn isOpen_ball fun u hu => by
        rw [stopAt_apply, min_eq_left hu]
    -- the occupation before the exit
    set I : Path d → ℝ := fun ω =>
      ∫ t in Ioi (0 : ℝ), (Iic ((τ ω : ℝ≥0) : ℝ)).indicator
        (fun t => Real.exp (-lam * t) * F (ω t.toNNReal)) t with hIdef
    have hIeq : ∀ ω, I ω = ∫ t in Ioc (0 : ℝ) (τ ω), Real.exp (-lam * t) * F (ω t.toNNReal) := by
      intro ω
      show ∫ t in Ioi (0 : ℝ), (Iic ((τ ω : ℝ≥0) : ℝ)).indicator
        (fun t => Real.exp (-lam * t) * F (ω t.toNNReal)) t = _
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    have hIstop : ∀ ω, I (stopAt (τ ω) ω) = I ω := by
      intro ω
      rw [hIeq, hIeq, hτstop]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [stopAt_apply]
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr ht.2)]
    have hIm : Measurable I := by
      have hm : Measurable fun q : Path d × ℝ => (Iic ((τ q.1 : ℝ≥0) : ℝ)).indicator
          (fun t => Real.exp (-lam * t) * F (q.1 t.toNNReal)) q.2 := by
        have hset : MeasurableSet {q : Path d × ℝ | q.2 ∈ Iic ((τ q.1 : ℝ≥0) : ℝ)} :=
          measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp
            (hτm.comp measurable_fst))
        have hfun : Measurable fun q : Path d × ℝ => Real.exp (-lam * q.2) * F (q.1 q.2.toNNReal) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable).mul
            (hF.comp ((ContinuousEval.continuous_eval (F := Path d)).comp (continuous_fst.prodMk
              (continuous_real_toNNReal.comp continuous_snd))).measurable)
        have := hfun.indicator hset
        convert this using 1
        funext q
        by_cases hq : q.2 ∈ Iic ((τ q.1 : ℝ≥0) : ℝ)
        · rw [indicator_of_mem hq, indicator_of_mem (show q ∈ {q : Path d × ℝ |
            q.2 ∈ Iic ((τ q.1 : ℝ≥0) : ℝ)} from hq)]
        · rw [indicator_of_notMem hq, indicator_of_notMem (show q ∉ {q : Path d × ℝ |
            q.2 ∈ Iic ((τ q.1 : ℝ≥0) : ℝ)} from hq)]
      exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
    have hIle : ∀ ω, I ω ≤ occFun lam F ω := by
      intro ω
      rw [hIeq]
      unfold occFun
      refine setIntegral_mono_set ?_ ?_ ?_
      · refine ((exp_neg_integrableOn_Ioi 0 hlam).const_mul B).mono'
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
            (hF.comp (ω.continuous.comp continuous_real_toNNReal).measurable)).aestronglyMeasurable
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hFabs _) (Real.exp_pos _).le
      · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t _ =>
          mul_nonneg (Real.exp_pos _).le (hF0 _)
      · exact Ioc_subset_Ioi_self.eventuallyLE
    have hI0 : ∀ ω, 0 ≤ I ω := fun ω => by
      rw [hIeq]
      exact setIntegral_nonneg measurableSet_Ioc fun t _ => mul_nonneg (Real.exp_pos _).le (hF0 _)
    have hIint : ∀ Q' : Measure (Path d), IsProbabilityMeasure Q' → Integrable I Q' :=
      fun Q' _ => Integrable.of_bound hIm.aestronglyMeasurable (B / lam)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hI0 ω)]; exact (hIle ω).trans (hoccb ω))
    have hoccint : ∀ Q' : Measure (Path d), IsProbabilityMeasure Q' →
        Integrable (occFun lam F) Q' := fun Q' _ =>
      Integrable.of_bound (measurable_occFun hF).aestronglyMeasurable (B / lam)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_occFun_le hlam hFabs ω)
    have htransfer : ∀ G : Path d → ℝ, Measurable G → (∀ ω, G (stopAt (τ ω) ω) = G ω) →
        ∫ ω, G ω ∂Q = ∫ ω, G ω ∂R := by
      intro G hG hGs
      have h1 : ∫ ω, G ω ∂Q = ∫ γ, G γ ∂(Q.map fun ω => stopAt (τ ω) ω) := by
        rw [integral_map hstopm.aemeasurable hG.aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall fun ω => (hGs ω).symm)
      have h2 : ∫ ω, G ω ∂R = ∫ γ, G γ ∂(R.map fun ω => stopAt (τ ω) ω) := by
        rw [integral_map hstopm.aemeasurable hG.aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall fun ω => (hGs ω).symm)
      rw [h1, h2, hstoplaw]
    -- (i) the part before the exit
    have hi : ∫ ω, I ω ∂Q ≤ C * Fp := by
      rw [htransfer I hIm hIstop]
      calc ∫ ω, I ω ∂R ≤ ∫ ω, occFun lam F ω ∂R :=
            integral_mono (hIint R inferInstance) (hoccint R inferInstance) hIle
        _ = occ R lam F := (occ_eq_integral_occFun' hlam hF hFabs R).symm
        _ ≤ |occ R lam F| := le_abs_self _
        _ ≤ C * Fp := hkry hR hF ⟨B, hFabs⟩ hFcs
    -- (ii) the restart at the exit
    have hτF := measurable_stoppingTime_past hτst
    have hwF : Measurable[hτst.measurableSpace] fun ω => Real.exp (-lam * τ ω) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp hτF))
    have hii : ∫ ω, Real.exp (-lam * τ ω) * occFun lam F (restartPath (τ ω) ω) ∂Q ≤
        (∫ ω, Real.exp (-lam * τ ω) ∂Q) * Θ := by
      refine integral_weight_mul_restart_le hτst hwF (fun ω => (Real.exp_pos _).le)
        (fun ω => Real.exp_le_one_iff.mpr (by
          have : (0 : ℝ) ≤ τ ω := NNReal.coe_nonneg _
          nlinarith)) (measurable_occFun hF) (occFun_nonneg hF0) hoccb
        (S := univ) (fun ω h => absurd (mem_univ ω) h) hΘ0 fun B' hB' _ hB'0 => ?_
      have hsol := solvesMPLaw_stopRestart hL hQ hτst (fun ω => exitTimeTrunc_le_horizon ω) hB' hB'0
      have := hsol.1
      rw [← occ_eq_integral_occFun' hlam hF hFabs]
      exact hmem hsol
    -- (iii) the Laplace transform of the exit
    have hiii : ∫ ω, Real.exp (-lam * τ ω) ∂Q ≤ q := by
      have hexpm : Measurable fun ω => Real.exp (-lam * τ ω) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul
          (NNReal.continuous_coe.measurable.comp hτm))
      rw [htransfer _ hexpm fun ω => by rw [hτstop]]
      have hν : ν = Q.map (pathPosition 0) := hQ.2.1.symm
      have : IsProbabilityMeasure ν := by
        rw [hν]
        exact ⟨by rw [Measure.map_apply (measurable_pathPosition 0) MeasurableSet.univ,
          preimage_univ, measure_univ]⟩
      have hmix := solvesMPLaw_mixLaw (boundedOnTests_of_bddCoef hloc) hκ ν
      have hRmix : R = mixLaw ν κ := huniq hR hmix
      have hexpb : ∀ η : Path d, |Real.exp (-lam * τ η)| ≤ 1 := fun η => by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have : (0 : ℝ) ≤ τ η := NNReal.coe_nonneg _
        nlinarith
      rw [hRmix, integral_mixLaw hexpm hexpb]
      have hνW : ∀ᵐ y ∂ν, y ∈ W := by
        rw [ae_iff, hν]
        show (Q.map (pathPosition 0)) Wᶜ = 0
        rw [Measure.map_apply (measurable_pathPosition 0) measurableSet_closedBall.compl]
        exact hW
      calc ∫ y, ∫ η, Real.exp (-lam * τ η) ∂(κ y) ∂ν ≤ ∫ _y, q ∂ν := by
            refine integral_mono_ae ?_ (integrable_const q) ?_
            · refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun y => ?_)
              · have hsm : StronglyMeasurable fun y => ∫ η, Real.exp (-lam * τ η) ∂(κ y) :=
                  StronglyMeasurable.integral_kernel_prod_right'
                    (f := fun q : Vec d × Path d => Real.exp (-lam * τ q.2))
                    (hexpm.comp measurable_snd).stronglyMeasurable
                exact hsm.aestronglyMeasurable
              · rw [Real.norm_eq_abs]
                refine (abs_integral_le_integral_abs).trans ?_
                calc ∫ η, |Real.exp (-lam * τ η)| ∂(κ y) ≤ ∫ _η, (1 : ℝ) ∂(κ y) :=
                      integral_mono (Integrable.of_bound (continuous_abs.measurable.comp hexpm).aestronglyMeasurable 1
                        (Eventually.of_forall fun η => by
                          rw [Real.norm_eq_abs, abs_abs]; exact hexpb η))
                        (integrable_const 1) fun η => hexpb η
                  _ = 1 := by simp
            · filter_upwards [hνW] with y hy
              exact hexit y hy
        _ = q := by simp
    calc occ Q lam F = ∫ ω, occFun lam F ω ∂Q := occ_eq_integral_occFun' hlam hF hFabs Q
      _ = ∫ ω, (I ω + Real.exp (-lam * τ ω) * occFun lam F (restartPath (τ ω) ω)) ∂Q := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only
          rw [occFun_split hlam hF hFabs (τ ω) ω, hIeq]
      _ = ∫ ω, I ω ∂Q + ∫ ω, Real.exp (-lam * τ ω) *
            occFun lam F (restartPath (τ ω) ω) ∂Q := by
          refine integral_add (hIint Q inferInstance) ?_
          refine Integrable.of_bound ((Real.continuous_exp.measurable.comp (measurable_const.mul
            (NNReal.continuous_coe.measurable.comp hτm))).mul
            ((measurable_occFun hF).comp hθ)).aestronglyMeasurable (B / lam)
            (Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans
            (abs_occFun_le hlam hFabs _)
          have : (0 : ℝ) ≤ τ ω := NNReal.coe_nonneg _
          nlinarith
      _ ≤ C * Fp + q * Θ := add_le_add hi (hii.trans (by
          rw [mul_comm q Θ, mul_comm _ Θ]
          exact mul_le_mul_of_nonneg_left hiii hΘ0))
  -- Step 2: general laws, through the hitting time of the half ball
  have hq0 : 0 ≤ q := (integral_nonneg fun _ => (Real.exp_pos _).le).trans
    (hexit c (mem_closedBall_self (by linarith)))
  have hΘ1 : 0 ≤ C * Fp + q * Θ := add_nonneg hKFp (mul_nonneg hq0 hΘ0)
  have hWo : IsOpen Wᶜ := isClosed_closedBall.isOpen_compl
  have hMI : ∀ {μ' : Measure (Vec d)} {P' : Measure (Path d)}, SolvesMPLaw L μ' P' →
      occ P' lam F ≤ C * Fp + K * Θ := by
    intro μ' P' hP'
    have := hP'.1
    set h := exitTimeTrunc Wᶜ N with hhdef
    have hhst := isStoppingTime_exitTimeTrunc_path (V := Wᶜ) hWo N
    have hhm := measurable_exitTimeTrunc (d := d) hWo (V := Wᶜ) N
    have hθ := measurable_restartPath_random hhm
    have hhF := measurable_stoppingTime_past hhst
    have hzero : ∀ ω : Path d,
        ∫ t in Ioc (0 : ℝ) (h ω), Real.exp (-lam * t) * F (ω t.toNNReal) = 0 := by
      intro ω
      rw [integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have ht0 : (0 : ℝ) ≤ t := ht.1.le
      have htlt : t.toNNReal < h ω := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0]
        exact ht.2
      rw [hFc _ (mem_of_lt_exitTimeTrunc htlt), mul_zero]
    have hsplit : ∀ ω, occFun lam F ω =
        Real.exp (-lam * h ω) * occFun lam F (restartPath (h ω) ω) := fun ω => by
      rw [occFun_split hlam hF hFabs (h ω) ω, hzero, zero_add]
    set S := {ω : Path d | h ω < N} with hSdef
    have hSF : MeasurableSet[hhst.measurableSpace] S := measurableSet_lt hhF measurable_const
    set w1 : Path d → ℝ := S.indicator fun ω => Real.exp (-lam * h ω) with hw1def
    set w2 : Path d → ℝ := Sᶜ.indicator fun _ => Real.exp (-lam * N) with hw2def
    have hexpF : Measurable[hhst.measurableSpace] fun ω => Real.exp (-lam * h ω) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp hhF))
    have hw1F : Measurable[hhst.measurableSpace] w1 := hexpF.indicator hSF
    have hw2F : Measurable[hhst.measurableSpace] w2 := measurable_const.indicator hSF.compl
    have hexp_le : ∀ x : ℝ≥0, Real.exp (-lam * x) ≤ 1 := fun x =>
      Real.exp_le_one_iff.mpr (by
        have : (0 : ℝ) ≤ x := x.2
        nlinarith)
    have hw1b : ∀ ω, 0 ≤ w1 ω ∧ w1 ω ≤ 1 := fun ω => by
      by_cases hω : ω ∈ S
      · rw [hw1def, indicator_of_mem hω]
        exact ⟨(Real.exp_pos _).le, hexp_le _⟩
      · rw [hw1def, indicator_of_notMem hω]
        exact ⟨le_rfl, zero_le_one⟩
    have hw2b : ∀ ω, 0 ≤ w2 ω ∧ w2 ω ≤ Real.exp (-lam * N) := fun ω => by
      by_cases hω : ω ∈ Sᶜ
      · rw [hw2def, indicator_of_mem hω]
        exact ⟨(Real.exp_pos _).le, le_rfl⟩
      · rw [hw2def, indicator_of_notMem hω]
        exact ⟨le_rfl, (Real.exp_pos _).le⟩
    have hw : ∀ ω, Real.exp (-lam * h ω) = w1 ω + w2 ω := by
      intro ω
      by_cases hω : ω ∈ S
      · rw [hw1def, hw2def, indicator_of_mem hω,
          indicator_of_notMem (show ω ∉ Sᶜ from fun h' => h' hω), add_zero]
      · have hhN : h ω = N := le_antisymm (exitTimeTrunc_le_horizon ω) (not_lt.mp hω)
        rw [hw1def, hw2def, indicator_of_notMem hω, indicator_of_mem (show ω ∈ Sᶜ from hω),
          zero_add, hhN]
    have hbound1 : ∀ B' : Set (Path d), MeasurableSet[hhst.measurableSpace] B' → B' ⊆ S →
        P' B' ≠ 0 → ∫ η, occFun lam F η ∂(stopRestart P' B' h) ≤ C * Fp + q * Θ := by
      intro B' hB' hB'S hB'0
      have hsol := solvesMPLaw_stopRestart hL hP' hhst (fun ω => exitTimeTrunc_le_horizon ω)
        hB' hB'0
      have := hsol.1
      rw [← occ_eq_integral_occFun' hlam hF hFabs]
      refine hstep1 hsol ?_
      have hstart_m : MeasurableSet {η : Path d | η 0 ∉ W} :=
        ((continuous_eval_const (0 : ℝ≥0)).measurable measurableSet_closedBall).compl
      rw [stopRestart, Measure.smul_apply, Measure.map_apply hθ hstart_m,
        Measure.restrict_apply (hθ hstart_m)]
      have hempty : (fun ω => restartPath (h ω) ω) ⁻¹' {η | η 0 ∉ W} ∩ B' = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω => ?_
        have hnot := notMem_at_exitTimeTrunc hWo (hB'S hω.2)
        have hin : ω (h ω) ∈ W := by
          by_contra hc
          exact hnot hc
        exact hω.1 (by rw [restartPath_apply, add_zero]; exact hin)
      rw [hempty, measure_empty, smul_zero]
    have hbound2 : ∀ B' : Set (Path d), MeasurableSet[hhst.measurableSpace] B' → B' ⊆ univ →
        P' B' ≠ 0 → ∫ η, occFun lam F η ∂(stopRestart P' B' h) ≤ Θ := by
      intro B' hB' _ hB'0
      have hsol := solvesMPLaw_stopRestart hL hP' hhst (fun ω => exitTimeTrunc_le_horizon ω)
        hB' hB'0
      have := hsol.1
      rw [← occ_eq_integral_occFun' hlam hF hFabs]
      exact hmem hsol
    have hI1 := integral_weight_mul_restart_le hhst hw1F (fun ω => (hw1b ω).1)
      (fun ω => (hw1b ω).2) (measurable_occFun hF) (occFun_nonneg hF0) hoccb (S := S)
      (fun ω hω => by rw [hw1def, indicator_of_notMem hω]) hΘ1 hbound1
    have hI2 := integral_weight_mul_restart_le hhst hw2F (fun ω => (hw2b ω).1)
      (fun ω => (hw2b ω).2.trans (hexp_le N)) (measurable_occFun hF) (occFun_nonneg hF0) hoccb
      (S := univ) (fun ω h' => absurd (mem_univ ω) h') hΘ0 hbound2
    have hw1m : Measurable w1 := hw1F.mono hhst.measurableSpace_le le_rfl
    have hw2m : Measurable w2 := hw2F.mono hhst.measurableSpace_le le_rfl
    have hw1int : ∫ ω, w1 ω ∂P' ≤ 1 := by
      refine (integral_mono (Integrable.of_bound hw1m.aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hw1b ω).1]; exact (hw1b ω).2))
        (integrable_const 1) fun ω => (hw1b ω).2).trans ?_
      simp
    have hw2int : ∫ ω, w2 ω ∂P' ≤ Real.exp (-lam * N) := by
      refine (integral_mono (Integrable.of_bound hw2m.aestronglyMeasurable (Real.exp (-lam * N))
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hw2b ω).1]; exact (hw2b ω).2))
        (integrable_const _) fun ω => (hw2b ω).2).trans ?_
      simp
    have hΦθ : Measurable fun ω => occFun lam F (restartPath (h ω) ω) :=
      (measurable_occFun hF).comp hθ
    have hΦθb : ∀ ω, |occFun lam F (restartPath (h ω) ω)| ≤ B / lam := fun ω =>
      abs_occFun_le hlam hFabs _
    have hint1 : Integrable (fun ω => w1 ω * occFun lam F (restartPath (h ω) ω)) P' :=
      Integrable.of_bound (hw1m.mul hΦθ).aestronglyMeasurable (B / lam)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw1b ω).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hw1b ω).2).trans (hΦθb ω))
    have hint2 : Integrable (fun ω => w2 ω * occFun lam F (restartPath (h ω) ω)) P' :=
      Integrable.of_bound (hw2m.mul hΦθ).aestronglyMeasurable (B / lam)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw2b ω).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((hw2b ω).2.trans (hexp_le N))).trans
            (hΦθb ω))
    calc occ P' lam F = ∫ ω, occFun lam F ω ∂P' := occ_eq_integral_occFun' hlam hF hFabs P'
      _ = ∫ ω, (w1 ω * occFun lam F (restartPath (h ω) ω) +
            w2 ω * occFun lam F (restartPath (h ω) ω)) ∂P' := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only
          rw [hsplit ω, hw ω, add_mul]
      _ = ∫ ω, w1 ω * occFun lam F (restartPath (h ω) ω) ∂P' +
            ∫ ω, w2 ω * occFun lam F (restartPath (h ω) ω) ∂P' := integral_add hint1 hint2
      _ ≤ (∫ ω, w1 ω ∂P') * (C * Fp + q * Θ) + (∫ ω, w2 ω ∂P') * Θ := add_le_add hI1 hI2
      _ ≤ 1 * (C * Fp + q * Θ) + Real.exp (-lam * N) * Θ :=
          add_le_add (mul_le_mul_of_nonneg_right hw1int hΘ1)
            (mul_le_mul_of_nonneg_right hw2int hΘ0)
      _ = C * Fp + K * Θ := by rw [hKdef]; ring
  have hΘle : Θ ≤ C * Fp + K * Θ :=
    csSup_le ⟨_, _, _, hP, rfl⟩ (by rintro _ ⟨μ', P', hP', rfl⟩; exact hMI hP')
  have h1K : 0 < 1 - K := by linarith
  calc occ P lam F ≤ Θ := hmem hP
    _ ≤ C * Fp / (1 - K) := by
        rw [le_div_iff₀ h1K]
        nlinarith

end EinsteinFull.StroockVaradhan
