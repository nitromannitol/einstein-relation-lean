import EinsteinFull.StroockVaradhan.BrownianMP
import EinsteinFull.StroockVaradhan.GaussAffine
import EinsteinFull.StroockVaradhan.ConstantExistence

/-!
# Existence for constant coefficients with drift

For a Brownian law `W` with identity covariance, a matrix `S` and a vector `c`, the law of
`X_t = x + S γ_t + t c` with `x` distributed by `μ` and `γ` by `W` solves the martingale problem
for the constant coefficients `(S Sᵀ, c)` with initial law `μ`. By the Markov property,
`∫_B f(X_u) dW = ∫_B gaff S c (u - s) f (X_s) dW` for past events `B`, and the time derivative of
`gaff` closes the martingale identity. With `S` the symmetric square root of a symmetric positive
definite `A₀` this gives existence for `(A₀, c)`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The affine image `t ↦ x + S γ_t + t c` of a path. -/
noncomputable def affPath (S : Mat d) (c : Vec d) (x : Vec d) (γ : Path d) : Path d :=
  ⟨fun t => x + S.mulVec (γ t) + (t : ℝ) • c,
    (continuous_const.add ((matCLM S).continuous.comp γ.continuous)).add
      (NNReal.continuous_coe.smul continuous_const)⟩

@[simp] theorem affPath_apply (S : Mat d) (c : Vec d) (x : Vec d) (γ : Path d) (t : ℝ≥0) :
    affPath S c x γ t = x + S.mulVec (γ t) + (t : ℝ) • c := rfl

theorem continuous_affPath_uncurry (S : Mat d) (c : Vec d) :
    Continuous fun p : Vec d × Path d => affPath S c p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact ((continuous_fst.comp continuous_fst).add ((matCLM S).continuous.comp
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).add
    ((NNReal.continuous_coe.comp continuous_snd).smul continuous_const)

theorem measurableSet_affPath_preimage (S : Mat d) (c : Vec d) (x : Vec d) (s : ℝ≥0)
    {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B) :
    MeasurableSet[pathFiltration d s] (affPath S c x ⁻¹' B) := by
  have hle : MeasurableSpace.comap (affPath S c x) (pathFiltration d s) ≤ pathFiltration d s := by
    change MeasurableSpace.comap _ (⨆ j ≤ s, MeasurableSpace.comap (pathPosition j) _) ≤
      ⨆ j ≤ s, MeasurableSpace.comap (pathPosition j) _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun j hj => le_iSup₂_of_le j hj ?_
    have e : pathPosition j ∘ affPath (d := d) S c x =
        (fun y => x + S.mulVec y + (j : ℝ) • c) ∘ pathPosition j := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((continuous_const.add (matCLM S).continuous).add continuous_const).measurable.comap_le
  exact hle _ ⟨B, hB, rfl⟩

theorem measurable_gaff_uncurry (S : Mat d) (c : Vec d) {g : Vec d → ℝ} (hg : Measurable g) :
    Measurable fun p : ℝ × Vec d => gaff S c p.1 g p.2 := by
  have h : Measurable fun q : (ℝ × Vec d) × Vec d =>
      g (q.1.2 + q.1.1 • c + Real.sqrt q.1.1 • S.mulVec q.2) :=
    hg.comp (((measurable_snd.comp measurable_fst).add
      ((measurable_fst.comp measurable_fst).smul measurable_const)).add
      ((Real.continuous_sqrt.measurable.comp (measurable_fst.comp measurable_fst)).smul
        ((matCLM S).continuous.measurable.comp measurable_snd)))
  unfold gaff
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The Markov property along the affine image of Brownian motion. -/
theorem setIntegral_affine_markov {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (S : Mat d) (c x : Vec d) {s u : ℝ≥0} (hsu : s ≤ u) {B : Set (Path d)}
    (hB : MeasurableSet[pathFiltration d s] B) {g : Vec d → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) :
    ∫ γ in B, g (x + S.mulVec (γ u) + (u : ℝ) • c) ∂W =
      ∫ γ in B, gaff S c ((u : ℝ) - s) g (x + S.mulVec (γ s) + (s : ℝ) • c) ∂W := by
  have hm : Measurable fun z : Vec d => g (x + S.mulVec z + (u : ℝ) • c) :=
    hg.comp ((continuous_const.add (matCLM S).continuous).add continuous_const).measurable
  rw [setIntegral_brownian_markov hW hsu hB hm (fun y => hC _)]
  refine setIntegral_congr_fun ((pathFiltration d).le s _ hB) fun γ _ => ?_
  unfold heat gaff
  rw [NNReal.coe_sub hsu]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  congr 1
  ext i
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The bound for the generator with constant coefficients. -/
theorem abs_svGenerator_const_le (S : Mat d) (c : Vec d) {g : Vec d → ℝ} {m : ℝ}
    (hg : BoundedC2 m g) (y : Vec d) :
    |External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) g y| ≤
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d, |∑ l, S i l * S j l| * m + ∑ i, |c i| * m := by
  rw [svGenerator_const_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.abs_D2_le i j y) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg.abs_D1_le i y) (abs_nonneg _)

theorem continuous_svGenerator_const (S : Mat d) (c : Vec d) {g : Vec d → ℝ} {m : ℝ}
    (hg : BoundedC2 m g) :
    Continuous (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) g) := by
  have h : (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) g) =
      fun y => (1 / 2 : ℝ) * ∑ i, ∑ j, (∑ l, S i l * S j l) * D2 g i j y + ∑ i, c i * D1 g i y :=
    funext fun y => svGenerator_const_apply S c g y
  rw [h]
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (hg.continuous_D2' i j))).add
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hg.continuous_D1 i))

/-- The integrated form of the time derivative of `gaff`. -/
theorem integral_gaff_gen (S : Mat d) (c : Vec d) {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f)
    (p : Vec d) {T : ℝ} (hT : 0 ≤ T) :
    ∫ r in (0 : ℝ)..T,
      gaff S c r (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) f) p =
      gaff S c T f p - f p := by
  have hc : Continuous fun r => gaff S c r f p :=
    continuous_gaff_time S c hf.1.continuous (fun y => hf.abs_le y) p
  have hcl : Continuous fun r =>
      gaff S c r (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) f) p :=
    continuous_gaff_time S c (continuous_svGenerator_const S c hf)
      (fun y => abs_svGenerator_const_le S c hf y) p
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc.continuousOn
    (fun r hr => hasDerivAt_gaff S c hf p hr.1) (hcl.intervalIntegrable 0 T), gaff_zero]

theorem continuous_affPath (S : Mat d) (c x : Vec d) : Continuous (affPath S c x) :=
  (continuous_affPath_uncurry S c).comp (continuous_const.prodMk continuous_id)

/-- The martingale identity along the affine image of Brownian motion. -/
theorem setIntegral_compensatedTest_affine {W : Measure (Path d)}
    (hW : IsBrownianLaw (1 : Mat d) W) (S : Mat d) (c x : Vec d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) {s t : ℝ≥0} (hst : s ≤ t)
    {B : Set (Path d)} (hB : MeasurableSet[pathFiltration d s] B) :
    ∫ γ in B, (compensatedTest (External.Draft.svGenerator (fun _ => S * S.transpose)
        (fun _ => c)) f t (affPath S c x γ) -
      compensatedTest (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c)) f s
        (affPath S c x γ)) ∂W = 0 := by
  have := hW.1
  obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
  set L := External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) with hLdef
  set K : ℝ := (1 / 2) * ∑ i : Fin d, ∑ j : Fin d, |∑ l, S i l * S j l| * m + ∑ i, |c i| * m
    with hK
  have hLb : ∀ y, |L f y| ≤ K := fun y => abs_svGenerator_const_le S c hm y
  have hLc : Continuous (L f) := continuous_svGenerator_const S c hm
  have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
  have hfb : ∀ y, |f y| ≤ m := hm.abs_le
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  set X := affPath S c x with hX
  have hXc : Continuous X := continuous_affPath S c x
  have hcont_path : ∀ γ : Path d, Continuous fun u : ℝ => L f (X γ u.toNNReal) :=
    fun γ => hLc.comp ((X γ).continuous.comp continuous_real_toNNReal)
  have hdiff : ∀ γ : Path d, compensatedTest L f t (X γ) - compensatedTest L f s (X γ) =
      f (X γ t) - f (X γ s) - ∫ u in Ioc (s : ℝ) t, L f (X γ u.toNNReal) := by
    intro γ
    unfold compensatedTest
    rw [← intervalIntegral.integral_of_le hst',
      ← intervalIntegral.integral_interval_sub_left ((hcont_path γ).intervalIntegrable 0 t)
        ((hcont_path γ).intervalIntegrable 0 s)]
    ring
  simp_rw [hdiff]
  have hfm : ∀ r : ℝ≥0, Measurable fun γ : Path d => f (X γ r) := fun r =>
    (hf.continuous.comp ((continuous_eval_const r).comp hXc)).measurable
  have hfi : ∀ r : ℝ≥0, IntegrableOn (fun γ : Path d => f (X γ r)) B W := fun r =>
    ((integrable_const m).mono' (hfm r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hfb _)).integrableOn
  have hXs : Measurable fun γ : Path d => X γ s := ((continuous_eval_const s).comp hXc).measurable
  have hhm : Measurable fun γ : Path d => gaff S c ((t : ℝ) - s) f (X γ s) :=
    (measurable_gaff_uncurry S c hf.continuous.measurable).comp (measurable_const.prodMk hXs)
  have hhi : IntegrableOn (fun γ : Path d => gaff S c ((t : ℝ) - s) f (X γ s)) B W :=
    ((integrable_const m).mono' hhm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ => by
        rw [Real.norm_eq_abs]; exact abs_gaff_le S c hfb _ _)).integrableOn
  obtain ⟨G, hGdef⟩ : ∃ G : Path d × ℝ → ℝ, G = fun q => L f (X q.1 q.2.toNNReal) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hGdef]
    refine hLc.measurable.comp ?_
    exact (continuous_eval.comp ((hXc.comp continuous_fst).prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable
  have hGb : ∀ q, ‖G q‖ ≤ K := fun q => by rw [hGdef, Real.norm_eq_abs]; exact hLb _
  have hp : Measurable fun q : Path d × ℝ => (q.2 - (s : ℝ), X q.1 s) :=
    (measurable_snd.sub measurable_const).prodMk (hXs.comp measurable_fst)
  obtain ⟨H, hHdef⟩ : ∃ H : Path d × ℝ → ℝ, H = (fun p : ℝ × Vec d => gaff S c p.1 (L f) p.2) ∘
      (fun q : Path d × ℝ => (q.2 - (s : ℝ), X q.1 s)) := ⟨_, rfl⟩
  have hHm : Measurable H := by
    rw [hHdef]
    exact (measurable_gaff_uncurry S c hLc.measurable).comp hp
  have hHb : ∀ q, ‖H q‖ ≤ K := fun q => by
    rw [hHdef, Function.comp_apply, Real.norm_eq_abs]
    exact abs_gaff_le S c hLb _ _
  have hGi : Integrable G ((W.restrict B).prod (volume.restrict (Ioc (s : ℝ) t))) :=
    (integrable_const _).mono' hGm.aestronglyMeasurable (Filter.Eventually.of_forall hGb)
  have hHi : Integrable H ((W.restrict B).prod (volume.restrict (Ioc (s : ℝ) t))) :=
    (integrable_const _).mono' hHm.aestronglyMeasurable (Filter.Eventually.of_forall hHb)
  have hIi : IntegrableOn (fun γ : Path d => ∫ u in Ioc (s : ℝ) t, L f (X γ u.toNNReal)) B W := by
    have h := hGi.integral_prod_left
    rw [hGdef] at h
    exact h
  have hswap : ∫ γ in B, (∫ u in Ioc (s : ℝ) t, L f (X γ u.toNNReal)) ∂W =
      ∫ γ in B, (gaff S c ((t : ℝ) - s) f (X γ s) - f (X γ s)) ∂W := by
    have e1 := integral_integral_swap (f := fun γ u => G (γ, u)) hGi
    have e2 := integral_integral_swap (f := fun γ u => H (γ, u)) hHi
    simp only [hGdef, hHdef, Function.comp_apply] at e1 e2
    rw [e1]
    have e3 : ∫ u in Ioc (s : ℝ) t, ∫ γ in B, L f (X γ u.toNNReal) ∂W =
        ∫ u in Ioc (s : ℝ) t, ∫ γ in B, gaff S c (u - s) (L f) (X γ s) ∂W := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hu0 : (0 : ℝ) ≤ u := (NNReal.coe_nonneg s).trans hu.1.le
      have hsu : s ≤ u.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu0]
        exact hu.1.le
      have hmk : ∫ γ in B, L f (X γ u.toNNReal) ∂W =
          ∫ γ in B, gaff S c ((u.toNNReal : ℝ) - s) (L f) (X γ s) ∂W :=
        setIntegral_affine_markov hW S c x hsu hB hLc.measurable hLb
      rw [hmk, Real.coe_toNNReal u hu0]
    rw [e3, ← e2]
    refine setIntegral_congr_fun hBm fun γ _ => ?_
    have hT : (0 : ℝ) ≤ (t : ℝ) - s := by linarith
    rw [← intervalIntegral.integral_of_le hst',
      intervalIntegral.integral_comp_sub_right (fun r => gaff S c r (L f) (X γ s)), sub_self,
      integral_gaff_gen S c hm _ hT]
  have hmarkov : ∫ γ in B, f (X γ t) ∂W = ∫ γ in B, gaff S c ((t : ℝ) - s) f (X γ s) ∂W :=
    setIntegral_affine_markov hW S c x hst hB hf.continuous.measurable hfb
  have h12 : IntegrableOn (fun γ : Path d => f (X γ t) - f (X γ s)) B W := (hfi t).sub (hfi s)
  rw [integral_sub h12 hIi, integral_sub (hfi t) (hfi s), hswap,
    integral_sub hhi (hfi s), hmarkov]
  ring

/-- The affine image of Brownian motion from an initial law solves the martingale problem for the
constant coefficients `(S Sᵀ, c)`. -/
theorem solvesMPLaw_affine {W : Measure (Path d)} (hW : IsBrownianLaw (1 : Mat d) W)
    (S : Mat d) (c : Vec d) (μ : Measure (Vec d)) [IsProbabilityMeasure μ] :
    SolvesMPLaw (External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c)) μ
      ((μ.prod W).map fun p => affPath S c p.1 p.2) := by
  have := hW.1
  have hT : Measurable fun p : Vec d × Path d => affPath S c p.1 p.2 :=
    (continuous_affPath_uncurry S c).measurable
  set L := External.Draft.svGenerator (fun _ => S * S.transpose) (fun _ => c) with hLdef
  refine ⟨⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    ?_, fun f hf hc s t hst B hB => ?_⟩
  · rw [Measure.map_map (measurable_pathPosition 0) hT]
    have hae : (pathPosition 0 ∘ fun p : Vec d × Path d => affPath S c p.1 p.2) =ᵐ[μ.prod W]
        Prod.fst := by
      have h0 : ∀ᵐ γ ∂W, γ 0 = 0 := hW.2.2.2.1
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with p hp
      simp [pathPosition, affPath_apply, hp]
    rw [Measure.map_congr hae, Measure.map_fst_prod, measure_univ, one_smul]
  · obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
    have hBm : MeasurableSet B := (pathFiltration d).le s _ hB
    have hLc : Continuous (L f) := continuous_svGenerator_const S c hm
    have hadapt := stronglyAdapted_compensatedTest_of_measurable L f hf.continuous hLc.measurable
    have hmeas (r : ℝ≥0) : Measurable (compensatedTest L f r) :=
      ((hadapt r).mono ((pathFiltration d).le r)).measurable
    set Kb : ℝ := (1 / 2) * ∑ i : Fin d, ∑ j : Fin d, |∑ l, S i l * S j l| * m + ∑ i, |c i| * m
    have hLb : ∀ y, |L f y| ≤ Kb := fun y => abs_svGenerator_const_le S c hm y
    set Φ : Path d → ℝ := fun γ => compensatedTest L f t γ - compensatedTest L f s γ with hΦ
    have hΦm : Measurable Φ := (hmeas t).sub (hmeas s)
    set K : ℝ := (2 * m + Kb * t) + (2 * m + Kb * s) with hK
    have hΦb : ∀ γ, ‖Φ γ‖ ≤ K := fun γ => by
      rw [hΦ]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact norm_compensatedTest_le L f (fun y => hm.abs_le y) hLb t γ
      · exact norm_compensatedTest_le L f (fun y => hm.abs_le y) hLb s γ
    rw [setIntegral_map hBm hΦm.aestronglyMeasurable hT.aemeasurable]
    have hE : MeasurableSet ((fun p : Vec d × Path d => affPath S c p.1 p.2) ⁻¹' B) := hT hBm
    rw [← integral_indicator hE]
    have hint : Integrable (((fun p : Vec d × Path d => affPath S c p.1 p.2) ⁻¹' B).indicator
        (fun p => Φ (affPath S c p.1 p.2))) (μ.prod W) := by
      refine (integrable_const K).mono' ((hΦm.comp hT).indicator hE).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ (fun p : Vec d × Path d => affPath S c p.1 p.2) ⁻¹' B
      · rw [Set.indicator_of_mem hp]
        exact hΦb _
      · rw [Set.indicator_of_notMem hp, norm_zero]
        exact (norm_nonneg _).trans (hΦb (affPath S c p.1 p.2))
    rw [integral_prod _ hint]
    have hx : ∀ x : Vec d, ∫ γ, ((fun p : Vec d × Path d => affPath S c p.1 p.2) ⁻¹' B).indicator
        (fun p => Φ (affPath S c p.1 p.2)) (x, γ) ∂W = 0 := by
      intro x
      have hfun : (fun γ => ((fun p : Vec d × Path d => affPath S c p.1 p.2) ⁻¹' B).indicator
          (fun p => Φ (affPath S c p.1 p.2)) (x, γ)) =
          (affPath S c x ⁻¹' B).indicator (fun γ => Φ (affPath S c x γ)) := by
        funext γ
        by_cases hγ : affPath S c x γ ∈ B
        · rw [Set.indicator_of_mem (show (x, γ) ∈ (fun p : Vec d × Path d =>
            affPath S c p.1 p.2) ⁻¹' B from hγ), Set.indicator_of_mem (show γ ∈
            affPath S c x ⁻¹' B from hγ)]
        · rw [Set.indicator_of_notMem (show (x, γ) ∉ (fun p : Vec d × Path d =>
            affPath S c p.1 p.2) ⁻¹' B from hγ), Set.indicator_of_notMem (show γ ∉
            affPath S c x ⁻¹' B from hγ)]
      rw [hfun, integral_indicator ((continuous_affPath S c x).measurable hBm)]
      exact setIntegral_compensatedTest_affine hW S c x hf hc hst
        (measurableSet_affPath_preimage S c x s hB)
    calc ∫ x, ∫ γ, ((fun p : Vec d × Path d => affPath S c p.1 p.2) ⁻¹' B).indicator
          (fun p => Φ (affPath S c p.1 p.2)) (x, γ) ∂W ∂μ = ∫ _x, (0 : ℝ) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hx)
      _ = 0 := integral_zero _ _

/-- Existence for constant coefficients: a symmetric positive definite diffusion matrix and a
constant drift, from any initial law. -/
theorem exists_solvesMPLaw_const_drift {A₀ : Mat d} (hsym : A₀.transpose = A₀)
    (hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A₀.mulVec ξ)) (c : Vec d) (ν : Measure (Vec d))
    [IsProbabilityMeasure ν] :
    ∃ P : Measure (Path d),
      SolvesMPLaw (External.Draft.svGenerator (fun _ => A₀) (fun _ => c)) ν P := by
  obtain ⟨R, hRs, hRR, -⟩ := exists_symm_sqrt hsym hpos
  have h := solvesMPLaw_affine (External.DFGW.isBrownianLaw_independentBrownianPaths d) R c ν
  rw [hRs, hRR] at h
  exact ⟨_, h⟩

/-- Well-posedness for constant coefficients: a symmetric positive definite diffusion matrix and a
constant drift give exactly one solution from every initial law. -/
theorem existsUnique_solvesMPLaw_const (hd : 0 < d) {A₀ : Mat d} (hsym : A₀.transpose = A₀)
    (hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A₀.mulVec ξ)) (c : Vec d) (ν : Measure (Vec d))
    [IsProbabilityMeasure ν] :
    ∃! P : Measure (Path d),
      SolvesMPLaw (External.Draft.svGenerator (fun _ => A₀) (fun _ => c)) ν P := by
  obtain ⟨P, hP⟩ := exists_solvesMPLaw_const_drift hsym hpos c ν
  obtain ⟨κ, hκ, huniq⟩ := exists_uniqueness_of_close_to_constant hd hsym hpos
  set M : ℝ := ∑ i, ∑ j, |A₀ i j| + ∑ i, |c i| with hM
  have hAb : ∀ (y : Vec d) (i j : Fin d), |A₀ i j| ≤ M := by
      intro _ i j
      have h1 : |A₀ i j| ≤ ∑ j', |A₀ i j'| :=
        Finset.single_le_sum (f := fun j' => |A₀ i j'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      have h2 : ∑ j', |A₀ i j'| ≤ ∑ i', ∑ j', |A₀ i' j'| :=
        Finset.single_le_sum (f := fun i' => ∑ j', |A₀ i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h3 : 0 ≤ ∑ i', |c i'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
  have hbb : ∀ (y : Vec d) (k : Fin d), |c k| ≤ M := by
      intro _ k
      have h1 : |c k| ≤ ∑ i, |c i| :=
        Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      have h2 : 0 ≤ ∑ i, ∑ j, |A₀ i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
  have hbdd : BddCoef (fun _ : Vec d => A₀) (fun _ => c) M :=
    ⟨fun _ _ => measurable_const, fun _ => measurable_const, hAb, hbb⟩
  refine ⟨P, hP, fun Q hQ => huniq hbdd (fun i j => uniformContinuous_const)
    (fun y i j => by simp [hκ.le]) hQ hP⟩

end EinsteinFull.StroockVaradhan
