import EinsteinFull.StroockVaradhan.DriftApprox
import EinsteinFull.StroockVaradhan.DispersionRoot

/-!
# Limits of martingale problems in the drift

Let `Pₙ` solve the martingale problem from `xₙ → x` for diffusion matrices equal to a continuous
`A` on larger and larger balls and for bounded measurable drifts `bₙ → b` in `Lᵖ` on balls, and
suppose that the discounted occupations of the `Pₙ` obey a Krylov bound
`|occ Pₙ λ F| ≤ C_R ‖F‖_p` for bounded measurable `F` vanishing outside the ball of radius `R`,
uniformly in `n`. Then every weak cluster point of the `Pₙ` solves the martingale problem for `A`
and `b` from `x`. The drifts are compared through a fixed continuous approximation of `b`: the
Krylov bound controls the time integrals of the differences, for the `Pₙ` directly and for the
cluster point after the bound is passed to the limit on continuous functions and extended to
bounded measurable ones.
-/

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-! ### The first-order part of the generator -/

/-- The first-order part of the generator. -/
noncomputable def driftPart (b : Vec d → Vec d) (f : Vec d → ℝ) (y : Vec d) : ℝ :=
  ∑ i, b y i * D1 f i y

theorem svGenerator_eq_add_driftPart (A : Vec d → Mat d) (b : Vec d → Vec d)
    (f : Vec d → ℝ) (y : Vec d) :
    External.Draft.svGenerator A b f y =
      External.Draft.svGenerator A 0 f y + driftPart b f y := by
  simp [External.Draft.svGenerator, driftPart, D1]

theorem D1_eq_zero_of_notMem {f : Vec d → ℝ} {y : Vec d} (hy : y ∉ tsupport f) (j : Fin d) :
    D1 f j y = 0 := by
  simp [D1, fderiv_of_notMem_tsupport (𝕜 := ℝ) hy]

theorem tsupport_D1_subset (f : Vec d → ℝ) (j : Fin d) : tsupport (D1 f j) ⊆ tsupport f := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport f)
  by_contra h
  exact (Function.mem_support.mp hz) (D1_eq_zero_of_notMem h j)

theorem D2_eq_zero_of_notMem {f : Vec d → ℝ} {y : Vec d} (hy : y ∉ tsupport f) (i j : Fin d) :
    D2 f i j y = 0 := by
  have hy' : y ∉ tsupport (D1 f j) := fun h => hy (tsupport_D1_subset f j h)
  show fderiv ℝ (D1 f j) y (unitVector i) = 0
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hy']
  rfl

theorem svGenerator_eq_zero_of_notMem (A : Vec d → Mat d) (b : Vec d → Vec d)
    {f : Vec d → ℝ} {y : Vec d} (hy : y ∉ tsupport f) :
    External.Draft.svGenerator A b f y = 0 := by
  have h1 : ∀ j, fderiv ℝ f y (unitVector j) = 0 := D1_eq_zero_of_notMem hy
  have h2 : ∀ i j, fderiv ℝ (fun z => fderiv ℝ f z (unitVector j)) y (unitVector i) = 0 :=
    D2_eq_zero_of_notMem hy
  simp [External.Draft.svGenerator, h1, h2]

/-- The generator on a test sees the diffusion matrix only on the support of the test. -/
theorem svGenerator_congr_tsupport {A A' : Vec d → Mat d} (b : Vec d → Vec d)
    {f : Vec d → ℝ} (h : ∀ y ∈ tsupport f, A' y = A y) :
    External.Draft.svGenerator A' b f = External.Draft.svGenerator A b f := by
  funext y
  by_cases hy : y ∈ tsupport f
  · simp only [External.Draft.svGenerator, h y hy]
  · rw [svGenerator_eq_zero_of_notMem _ _ hy, svGenerator_eq_zero_of_notMem _ _ hy]

theorem svGenerator_zero_eq (A : Vec d → Mat d) (f : Vec d → ℝ) :
    External.Draft.svGenerator A 0 f =
      fun y => (1 / 2 : ℝ) * ∑ i, ∑ j, A y i j * D2 f i j y := by
  funext y
  simp [External.Draft.svGenerator, D2]

theorem continuous_svGenerator_zero {A : Vec d → Mat d} (hA : Continuous A) {f : Vec d → ℝ}
    {m : ℝ} (hf : BoundedC2 m f) : Continuous (External.Draft.svGenerator A 0 f) := by
  rw [svGenerator_zero_eq]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp hA)).mul (hf.continuous_D2' i j))

theorem hasCompactSupport_svGenerator {A : Vec d → Mat d} {b : Vec d → Vec d}
    {f : Vec d → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (External.Draft.svGenerator A b f) :=
  HasCompactSupport.intro hc fun _ hy => svGenerator_eq_zero_of_notMem A b hy

theorem driftPart_eq_zero_of_notMem (b : Vec d → Vec d) {f : Vec d → ℝ} {y : Vec d}
    (hy : y ∉ tsupport f) : driftPart b f y = 0 := by
  simp [driftPart, D1_eq_zero_of_notMem hy]

theorem measurable_driftPart {b : Vec d → Vec d} (hb : Measurable b) {f : Vec d → ℝ} {m : ℝ}
    (hf : BoundedC2 m f) : Measurable (driftPart b f) :=
  Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hb).mul (hf.continuous_D1 i).measurable

theorem continuous_driftPart {b : Vec d → Vec d} (hb : ∀ i, Continuous fun y => b y i)
    {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f) : Continuous (driftPart b f) :=
  continuous_finsetSum _ fun i _ => (hb i).mul (hf.continuous_D1 i)

theorem abs_driftPart_le {b : Vec d → Vec d} {Λ : ℝ} (hbb : ∀ y i, |b y i| ≤ Λ)
    {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f) (y : Vec d) :
    |driftPart b f y| ≤ d * (Λ * m) := by
  unfold driftPart
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |b y i * D1 f i y| ≤ ∑ _i : Fin d, Λ * m := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hbb y i) (hf.abs_D1_le i y) (abs_nonneg _)
          ((abs_nonneg _).trans (hbb y i))
    _ = d * (Λ * m) := by simp

theorem driftPart_sub (b c : Vec d → Vec d) (f : Vec d → ℝ) (y : Vec d) :
    driftPart b f y - driftPart c f y = driftPart (fun z i => b z i - c z i) f y := by
  simp only [driftPart, ← Finset.sum_sub_distrib, sub_mul]

/-! ### Lᵖ norms of drift parts -/

/-- The `Lᵖ` norm of a drift part is controlled by the `Lᵖ` norms of the drift components on a
ball containing the support of the test. -/
theorem eLpNorm_driftPart_le {c : Vec d → Vec d} (hc : Measurable c) {f : Vec d → ℝ} {m : ℝ}
    (hf : BoundedC2 m f) {R : ℝ} (hR : tsupport f ⊆ closedBall 0 R) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    eLpNorm (driftPart c f) p volume ≤
      ∑ i, ‖m‖ₑ * eLpNorm (fun y => c y i) p (volume.restrict (closedBall 0 R)) := by
  have hsupp : Function.support (driftPart c f) ⊆ closedBall 0 R := fun y hy => by
    by_contra h
    exact (Function.mem_support.mp hy) (driftPart_eq_zero_of_notMem c fun h' => h (hR h'))
  rw [← eLpNorm_restrict_eq_of_support_subset
    (measurable_driftPart hc hf).aestronglyMeasurable hsupp]
  have heq : driftPart c f = ∑ i, fun y => c y i * D1 f i y := by
    funext y
    simp [driftPart, Finset.sum_apply]
  rw [heq]
  refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← eLpNorm_const_smul]
  refine eLpNorm_mono (((measurable_pi_apply i).comp hc).mul
    (hf.continuous_D1 i).measurable).aestronglyMeasurable fun y => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hf.abs_D1_le i y).trans (le_abs_self m)) (abs_nonneg _)

/-! ### Time integrals and occupations -/

theorem measurable_setIntegral_path {g : Vec d → ℝ} (hg : Measurable g) (S : Set ℝ) :
    Measurable fun η : Path d => ∫ u in S, g (η u.toNNReal) := by
  have hm : Measurable fun q : Path d × ℝ => g (q.1 q.2.toNNReal) :=
    hg.comp (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).measurable

theorem measurable_timeIntegral {g : Vec d → ℝ} (hg : Measurable g) (s t : ℝ) :
    Measurable fun η : Path d => ∫ u in s..t, g (η u.toNNReal) :=
  (measurable_setIntegral_path hg (Ioc s t)).sub (measurable_setIntegral_path hg (Ioc t s))

theorem intervalIntegrable_path {g : Vec d → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) (η : Path d) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => g (η u.toNNReal)) volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun'
    (hg.comp (η.continuous.comp continuous_real_toNNReal).measurable).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [Real.norm_eq_abs]
  exact hC _

theorem abs_timeIntegral_le {g : Vec d → ℝ} {C : ℝ} (hC : ∀ y, |g y| ≤ C) (η : Path d)
    {s t : ℝ} (hst : s ≤ t) : |∫ u in s..t, g (η u.toNNReal)| ≤ C * (t - s) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := fun u : ℝ => g (η u.toNNReal)) (C := C) fun u _ => by
      rw [Real.norm_eq_abs]; exact hC _
  rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t - s)] at h

/-- Time integrals over `[s, t]` against bounded continuous weights are controlled by the
discounted occupation of the absolute value. -/
theorem abs_integral_mul_timeIntegral_le {Q : Measure (Path d)} [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 0 < lam) {g : Vec d → ℝ} (hg : Measurable g) {Cg : ℝ}
    (hCg : ∀ y, |g y| ≤ Cg) (H : Path d →ᵇ ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    |∫ η, H η * (∫ u in (s : ℝ)..(t : ℝ), g (η u.toNNReal)) ∂Q| ≤
      ‖H‖ * (Real.exp (lam * t) * occ Q lam fun y => |g y|) := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hga : Measurable fun y => |g y| := continuous_abs.measurable.comp hg
  have hCa : ∀ y, |(fun y => |g y|) y| ≤ Cg := fun y => by simpa using hCg y
  have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg 0)
  have hpath : ∀ η : Path d, ‖H η * ∫ u in (s : ℝ)..(t : ℝ), g (η u.toNNReal)‖ ≤
      ‖H‖ * ∫ u in Ioc (s : ℝ) t, |g (η u.toNNReal)| := by
    intro η
    rw [norm_mul, intervalIntegral.integral_of_le hst']
    refine mul_le_mul (H.norm_coe_le_norm η) ?_ (norm_nonneg _) (norm_nonneg _)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [Real.norm_eq_abs]
  have hm2 : Measurable fun q : Path d × ℝ => |g (q.1 q.2.toNNReal)| :=
    hga.comp (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable
  have hint2 : Integrable (Function.uncurry fun (η : Path d) (u : ℝ) => |g (η u.toNNReal)|)
      (Q.prod (volume.restrict (Ioc (s : ℝ) t))) :=
    Integrable.of_bound hm2.aestronglyMeasurable Cg (Eventually.of_forall fun q => by
      simpa only [Function.uncurry, Real.norm_eq_abs, abs_abs] using hCg _)
  have hbnd : Integrable (fun η : Path d => ‖H‖ * ∫ u in Ioc (s : ℝ) t, |g (η u.toNNReal)|) Q :=
    (hint2.integral_prod_left).const_mul _
  calc |∫ η, H η * (∫ u in (s : ℝ)..(t : ℝ), g (η u.toNNReal)) ∂Q|
      ≤ ∫ η, ‖H‖ * (∫ u in Ioc (s : ℝ) t, |g (η u.toNNReal)|) ∂Q := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hbnd (Eventually.of_forall hpath)
    _ = ‖H‖ * ∫ u in Ioc (s : ℝ) t, ∫ η, |g (η u.toNNReal)| ∂Q := by
        rw [integral_const_mul, integral_integral_swap hint2]
    _ ≤ ‖H‖ * (Real.exp (lam * t) * occ Q lam fun y => |g y|) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hmeas := measurable_marginalMean (P := Q) hga
        have hnn : ∀ u : ℝ, 0 ≤ ∫ η, |g (η u.toNNReal)| ∂Q := fun u =>
          integral_nonneg fun η => abs_nonneg _
        have hle : ∀ u : ℝ, |∫ η, |g (η u.toNNReal)| ∂Q| ≤ Cg := fun u =>
          abs_marginalMean_le hCa u
        have h1 : ∫ u in Ioc (s : ℝ) t, ∫ η, |g (η u.toNNReal)| ∂Q ≤
            ∫ u in Ioc (s : ℝ) t, Real.exp (lam * t) *
              (Real.exp (-lam * u) * ∫ η, |g (η u.toNNReal)| ∂Q) := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun u hu => ?_
          · exact (integrable_const Cg).mono' hmeas.aestronglyMeasurable
              (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hle u)
          · refine ((integrable_const (Real.exp (lam * t) * Cg)).mono' ?_
              (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_))
            · exact (measurable_const.mul ((Real.continuous_exp.comp
                (continuous_const.mul continuous_id)).measurable.mul hmeas)).aestronglyMeasurable
            · rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, Real.abs_exp]
              have he : Real.exp (-lam * u) ≤ 1 := Real.exp_le_one_iff.mpr (by
                nlinarith [hu.1])
              have := hle u
              calc Real.exp (lam * t) * (Real.exp (-lam * u) * |∫ η, |g (η u.toNNReal)| ∂Q|)
                  ≤ Real.exp (lam * t) * (1 * Cg) := by
                    gcongr
                _ = Real.exp (lam * t) * Cg := by ring
          · rw [← mul_assoc, ← Real.exp_add]
            have h0 : 0 ≤ lam * t + -lam * u := by nlinarith [hu.2]
            have h1 : 1 ≤ Real.exp (lam * t + -lam * u) := Real.one_le_exp h0
            nlinarith [hnn u]
        refine h1.trans ?_
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine setIntegral_mono_set (integrableOn_occ hga hCa hlam) ?_ ?_
        · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u _ =>
            mul_nonneg (Real.exp_pos _).le (hnn u)
        · exact (show Ioc (s : ℝ) t ⊆ Ioi 0 from
            fun u hu => lt_of_le_of_lt hs0 hu.1).eventuallyLE

/-! ### Krylov bounds localized to balls -/

/-- A continuous cutoff equal to one on the ball of radius `r` and vanishing outside the ball of
radius `R`. -/
noncomputable def annulusCutoff (r R : ℝ) (y : Vec d) : ℝ :=
  min 1 (max 0 ((R - ‖y‖) / (R - r)))

theorem continuous_annulusCutoff (r R : ℝ) : Continuous (annulusCutoff (d := d) r R) :=
  continuous_const.min (continuous_const.max ((continuous_const.sub continuous_norm).div_const _))

theorem annulusCutoff_nonneg (r R : ℝ) (y : Vec d) : 0 ≤ annulusCutoff r R y :=
  le_min zero_le_one (le_max_left _ _)

theorem annulusCutoff_le_one (r R : ℝ) (y : Vec d) : annulusCutoff r R y ≤ 1 :=
  min_le_left _ _

theorem annulusCutoff_eq_one {r R : ℝ} (hrR : r < R) {y : Vec d} (hy : ‖y‖ ≤ r) :
    annulusCutoff r R y = 1 := by
  have h1 : 1 ≤ (R - ‖y‖) / (R - r) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact le_antisymm (min_le_left _ _) (le_min le_rfl (h1.trans (le_max_right _ _)))

theorem annulusCutoff_eq_zero {r R : ℝ} (hrR : r < R) {y : Vec d} (hy : R ≤ ‖y‖) :
    annulusCutoff r R y = 0 := by
  have h1 : (R - ‖y‖) / (R - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold annulusCutoff
  rw [max_eq_left h1, min_eq_right zero_le_one]

/-- An `Lᵖ` bound on occupation functionals of continuous functions vanishing outside a ball
extends to bounded measurable functions vanishing outside a smaller ball. -/
theorem abs_occ_le_of_continuous_bound_ball {lam : ℝ} (hlam : 0 < lam) (P : Measure (Path d))
    [IsFiniteMeasure P] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    {r R : ℝ} (hrR : r < R)
    (h : ∀ F : Vec d → ℝ, Continuous F → (∀ y, R ≤ ‖y‖ → F y = 0) →
      |occ P lam F| ≤ C * (eLpNorm F p volume).toReal)
    {F : Vec d → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (hFr : ∀ y, r < ‖y‖ → F y = 0) :
    |occ P lam F| ≤ C * (eLpNorm F p volume).toReal := by
  set ν := occMeasure P lam with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_occMeasure hlam P
  set χ : Vec d → ℝ≥0 := fun y => (annulusCutoff r R y).toNNReal with hχ
  have hχm : Measurable χ :=
    (continuous_real_toNNReal.comp (continuous_annulusCutoff r R)).measurable
  have hχv : ∀ y, ((χ y : ℝ≥0) : ℝ) = annulusCutoff r R y := fun y =>
    Real.coe_toNNReal _ (annulusCutoff_nonneg r R y)
  set ν' := ν.withDensity fun y => (χ y : ℝ≥0∞) with hν'
  have : IsFiniteMeasure ν' := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top ν univ) ?_)
    calc ∫⁻ y, (χ y : ℝ≥0∞) ∂ν ≤ ∫⁻ _y, 1 ∂ν := lintegral_mono fun y => by
          have : χ y ≤ 1 := by
            rw [hχ, Real.toNNReal_le_one]
            exact annulusCutoff_le_one r R y
          exact ENNReal.coe_le_one_iff.mpr this
      _ = ν univ := by rw [lintegral_one]
  have hint : ∀ G : Vec d → ℝ, ∫ y, G y ∂ν' = ∫ y, annulusCutoff r R y * G y ∂ν := fun G => by
    rw [hν', integral_withDensity_eq_integral_smul hχm]
    simp_rw [NNReal.smul_def, smul_eq_mul, hχv]
  have hcont : ∀ G : Vec d → ℝ, Continuous G → HasCompactSupport G →
      |∫ y, G y ∂ν'| ≤ C * (eLpNorm G p volume).toReal := by
    intro G hG hGc
    obtain ⟨BG, hBG⟩ := hG.bounded_above_of_compact_support hGc
    have hBG' : ∀ y, |G y| ≤ BG := fun y => by simpa only [Real.norm_eq_abs] using hBG y
    have hχG : Continuous fun y => annulusCutoff r R y * G y := (continuous_annulusCutoff r R).mul hG
    have hχGb : ∀ y, |annulusCutoff r R y * G y| ≤ BG := fun y => by
      rw [abs_mul, abs_of_nonneg (annulusCutoff_nonneg r R y)]
      calc annulusCutoff r R y * |G y| ≤ 1 * |G y| :=
            mul_le_mul_of_nonneg_right (annulusCutoff_le_one r R y) (abs_nonneg _)
        _ ≤ BG := by rw [one_mul]; exact hBG' y
    rw [hint, ← occ_eq_integral_occMeasure hlam hχG.measurable hχGb P]
    refine (h _ hχG fun y hy => by rw [annulusCutoff_eq_zero hrR hy, zero_mul]).trans ?_
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      (hG.memLp_of_hasCompactSupport hGc).eLpNorm_ne_top (eLpNorm_mono hχG.aestronglyMeasurable
        fun y => ?_)) hC
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (annulusCutoff_nonneg r R y)]
    calc annulusCutoff r R y * |G y| ≤ 1 * |G y| :=
          mul_le_mul_of_nonneg_right (annulusCutoff_le_one r R y) (abs_nonneg _)
      _ = |G y| := one_mul _
  have hmem : MemLp F p (volume + ν') := by
    set μ := volume + ν'
    have hK : MeasurableSet (closedBall (0 : Vec d) r) := measurableSet_closedBall
    have : IsFiniteMeasure (μ.restrict (closedBall 0 r)) := ⟨by
      rw [Measure.restrict_apply_univ, Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨(isCompact_closedBall 0 r).measure_lt_top,
        measure_lt_top _ _⟩⟩
    have hr : MemLp F p (μ.restrict (closedBall 0 r)) :=
      MemLp.of_bound hF.aestronglyMeasurable B
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
    have hi := (memLp_indicator_iff_restrict hK).mpr hr
    have heq : (closedBall (0 : Vec d) r).indicator F = F := by
      funext y
      by_cases hy : y ∈ closedBall (0 : Vec d) r
      · exact Set.indicator_of_mem hy F
      · rw [Set.indicator_of_notMem hy, hFr y (by
          rw [mem_closedBall, dist_zero_right] at hy
          exact not_le.mp hy)]
    rwa [heq] at hi
  have hFeq : (fun y => annulusCutoff r R y * F y) = F := by
    funext y
    by_cases hy : ‖y‖ ≤ r
    · rw [annulusCutoff_eq_one hrR hy, one_mul]
    · rw [hFr y (not_le.mp hy), mul_zero]
  have key := abs_integral_le_of_continuous_bound hp1 hptop hC hcont hmem
  rw [hint, hFeq] at key
  rw [occ_eq_integral_occMeasure hlam hF hB P]
  exact key

/-- A closed bound on the integral of a bounded continuous function, holding eventually along a
sequence of probability laws, holds at its weak cluster points. -/
theorem abs_integral_le_of_mapClusterPt {P : ProbabilityMeasure (Path d)}
    {Pn : ℕ → ProbabilityMeasure (Path d)} (hP : MapClusterPt P atTop Pn) (Φ : Path d →ᵇ ℝ)
    {c : ℝ} (hn : ∀ᶠ n in atTop, |∫ η, Φ η ∂(Pn n : Measure (Path d))| ≤ c) :
    |∫ η, Φ η ∂(P : Measure (Path d))| ≤ c := by
  have hS : IsClosed {μ : ProbabilityMeasure (Path d) | |∫ η, Φ η ∂(μ : Measure (Path d))| ≤ c} :=
    isClosed_le ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction Φ).abs)
      continuous_const
  by_contra hc
  obtain ⟨n, hn1, hn2⟩ := ((hP.frequently (hS.isOpen_compl.mem_nhds hc)).and_eventually hn).exists
  exact hn1 hn2

/-! ### The limit in the drift -/

theorem intervalIntegral_sub_path {G₁ G₂ : Vec d → ℝ} (hG₁ : Measurable G₁) (hG₂ : Measurable G₂)
    {C : ℝ} (hC₁ : ∀ y, |G₁ y| ≤ C) (hC₂ : ∀ y, |G₂ y| ≤ C) (η : Path d) (a b : ℝ) :
    (∫ u in a..b, G₁ (η u.toNNReal)) - ∫ u in a..b, G₂ (η u.toNNReal) =
      ∫ u in a..b, (G₁ (η u.toNNReal) - G₂ (η u.toNNReal)) :=
  (intervalIntegral.integral_sub (intervalIntegrable_path hG₁ hC₁ η a b)
    (intervalIntegrable_path hG₂ hC₂ η a b)).symm

theorem mpFunctional_sub_mpFunctional {f G₁ G₂ : Vec d → ℝ} (hG₁ : Measurable G₁)
    (hG₂ : Measurable G₂) {C : ℝ} (hC₁ : ∀ y, |G₁ y| ≤ C) (hC₂ : ∀ y, |G₂ y| ≤ C)
    (s t : ℝ≥0) (η : Path d) :
    mpFunctional f G₁ s t η - mpFunctional f G₂ s t η =
      ∫ u in (s : ℝ)..(t : ℝ), (G₂ (η u.toNNReal) - G₁ (η u.toNNReal)) := by
  rw [← intervalIntegral_sub_path hG₂ hG₁ hC₂ hC₁]
  unfold mpFunctional
  ring

theorem measurable_mpFunctional {f G : Vec d → ℝ} (hf : Continuous f) (hG : Measurable G)
    (s t : ℝ≥0) : Measurable (mpFunctional f G s t) :=
  ((hf.comp (continuous_eval_const t)).measurable.sub
    (hf.comp (continuous_eval_const s)).measurable).sub (measurable_timeIntegral hG s t)

theorem integrable_mul_mpFunctional {Q : Measure (Path d)} [IsFiniteMeasure Q] {f G : Vec d → ℝ}
    (hf : Continuous f) {Cf : ℝ} (hCf : ∀ y, |f y| ≤ Cf) (hG : Measurable G) {CG : ℝ}
    (hCG : ∀ y, |G y| ≤ CG) {s t : ℝ≥0} (hst : s ≤ t) (H : Path d →ᵇ ℝ) :
    Integrable (fun η => H η * mpFunctional f G s t η) Q :=
  Integrable.of_bound ((H.continuous.measurable.mul
    (measurable_mpFunctional hf hG s t))).aestronglyMeasurable
    (‖H‖ * (Cf + Cf + CG * ((t : ℝ) - s))) (Eventually.of_forall fun η => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (H.norm_coe_le_norm η) (abs_mpFunctional_le hCf hCG hst η) (abs_nonneg _)
        (norm_nonneg _))

theorem integrable_mul_timeIntegral {Q : Measure (Path d)} [IsFiniteMeasure Q] {G : Vec d → ℝ}
    (hG : Measurable G) {CG : ℝ} (hCG : ∀ y, |G y| ≤ CG) {s t : ℝ≥0} (hst : s ≤ t)
    (H : Path d →ᵇ ℝ) :
    Integrable (fun η => H η * ∫ u in (s : ℝ)..(t : ℝ), G (η u.toNNReal)) Q :=
  Integrable.of_bound ((H.continuous.measurable.mul
    (measurable_timeIntegral hG s t))).aestronglyMeasurable
    (‖H‖ * (CG * ((t : ℝ) - s))) (Eventually.of_forall fun η => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (H.norm_coe_le_norm η)
        (abs_timeIntegral_le hCG η (by exact_mod_cast hst)) (abs_nonneg _) (norm_nonneg _))

/-- The difference of compensated tests for a bounded measurable generator. -/
theorem compensatedTest_sub_eq_mpFunctional' {L : (Vec d → ℝ) → Vec d → ℝ} {f : Vec d → ℝ}
    (hLf : Measurable (L f)) {C : ℝ} (hC : ∀ y, |L f y| ≤ C) (s t : ℝ≥0) (η : Path d) :
    compensatedTest L f t η - compensatedTest L f s η = mpFunctional f (L f) s t η := by
  unfold compensatedTest mpFunctional
  rw [← intervalIntegral.integral_interval_sub_left (intervalIntegrable_path hLf hC η 0 t)
    (intervalIntegrable_path hLf hC η 0 s)]
  ring

/-- Krylov bounds on functions vanishing outside a ball pass to weak cluster points. -/
theorem abs_occ_le_of_mapClusterPt_ball {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hptop : p ≠ ∞) {Pn : ℕ → ProbabilityMeasure (Path d)} {P : ProbabilityMeasure (Path d)}
    (hP : MapClusterPt P atTop Pn) {R C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ n, ∀ F : Vec d → ℝ, Measurable F → (∃ B, ∀ y, |F y| ≤ B) →
      (∀ y, R + 1 < ‖y‖ → F y = 0) →
        |occ (Pn n : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal)
    {F : Vec d → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (hFR : ∀ y, R < ‖y‖ → F y = 0) :
    |occ (P : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal := by
  refine abs_occ_le_of_continuous_bound_ball hlam _ hp1 hptop hC (lt_add_one R)
    (fun G hG hGR => ?_) hF hB hFR
  have hGc : HasCompactSupport G :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (R + 1)) fun y hy => hGR y (by
      rw [mem_closedBall, dist_zero_right] at hy
      exact (not_le.mp hy).le)
  obtain ⟨BG, hBG⟩ := hG.bounded_above_of_compact_support hGc
  have hBG' : ∀ y, |G y| ≤ BG := fun y => by simpa only [Real.norm_eq_abs] using hBG y
  exact abs_occ_le_of_mapClusterPt hlam hG hBG' hP fun n =>
    hK n G hG.measurable ⟨BG, hBG'⟩ fun y hy => hGR y hy.le

/-- Under a Krylov bound, time integrals of a drift part against bounded continuous weights are
controlled by the `Lᵖ` norms of the drift components on a ball containing the support of the
test. -/
theorem abs_integral_mul_timeIntegral_driftPart_le {Q : Measure (Path d)}
    [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp1 : 1 ≤ p) {R C : ℝ}
    (hC : 0 ≤ C)
    (hK : ∀ F : Vec d → ℝ, Measurable F → (∃ B, ∀ y, |F y| ≤ B) → (∀ y, R < ‖y‖ → F y = 0) →
      |occ Q lam F| ≤ C * (eLpNorm F p volume).toReal)
    {c : Vec d → Vec d} (hc : Measurable c) {Λ : ℝ} (hcb : ∀ y i, |c y i| ≤ Λ)
    {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f) (hR : tsupport f ⊆ closedBall 0 R)
    (H : Path d →ᵇ ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    |∫ η, H η * (∫ u in (s : ℝ)..(t : ℝ), driftPart c f (η u.toNNReal)) ∂Q| ≤
      ‖H‖ * (Real.exp (lam * t) * (C * (m * ∑ i,
        (eLpNorm (fun y => c y i) p (volume.restrict (closedBall 0 R))).toReal))) := by
  have hm0 : 0 ≤ m := hf.nonneg
  have hg := measurable_driftPart hc hf
  have hgb := abs_driftPart_le hcb hf
  have hga : Measurable fun y => |driftPart c f y| := continuous_abs.measurable.comp hg
  refine (abs_integral_mul_timeIntegral_le hlam hg hgb H hst).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    (norm_nonneg _)
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : Vec d) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hfin : ∀ i, eLpNorm (fun y => c y i) p (volume.restrict (closedBall 0 R)) ≠ ∞ := fun i =>
    (MemLp.of_bound ((measurable_pi_apply i).comp hc).aestronglyMeasurable Λ
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hcb y i)).eLpNorm_ne_top
  have h1 : occ Q lam (fun y => |driftPart c f y|) ≤
      C * (eLpNorm (fun y => |driftPart c f y|) p volume).toReal := by
    refine (le_abs_self _).trans (hK _ hga ⟨d * (Λ * m), fun y => by
      rw [abs_abs]; exact hgb y⟩ fun y hy => ?_)
    have hy' : y ∉ tsupport f := fun h => by
      have := hR h
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    rw [driftPart_eq_zero_of_notMem c hy', abs_zero]
  have h2 : eLpNorm (fun y => |driftPart c f y|) p volume ≤
      ∑ i, ENNReal.ofReal m * eLpNorm (fun y => c y i) p (volume.restrict (closedBall 0 R)) := by
    refine (eLpNorm_mono hga.aestronglyMeasurable fun y => ?_).trans
      ((eLpNorm_driftPart_le hc hf hR hp1).trans_eq ?_)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    · simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg hm0]
  have hsum : ∀ i ∈ Finset.univ, ENNReal.ofReal m *
      eLpNorm (fun y => c y i) p (volume.restrict (closedBall 0 R)) ≠ ∞ := fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)
  have h3 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hsum) h2
  rw [ENNReal.toReal_sum hsum] at h3
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm0] at h3
  rw [Finset.mul_sum]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 hC)

/-- Weak cluster points of solutions of martingale problems whose drifts converge in `Lᵖ` on
balls solve the limiting martingale problem, under Krylov bounds uniform along the sequence. -/
theorem solvesMPLaw_of_mapClusterPt_drift {A : Vec d → Mat d} (hA : Continuous A)
    {As : ℕ → Vec d → Mat d} (hAs : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ y, ‖y‖ ≤ R → As n y = A y)
    {b : Vec d → Vec d} (hb : Measurable b) {bs : ℕ → Vec d → Vec d}
    (hbs : ∀ n, Measurable (bs n)) {Λ : ℝ} (hbb : ∀ y i, |b y i| ≤ Λ)
    (hbsb : ∀ n y i, |bs n y i| ≤ Λ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hlim : ∀ R : ℝ, ∀ i, Tendsto (fun n => eLpNorm (fun y => bs n y i - b y i) p
      (volume.restrict (closedBall 0 R))) atTop (𝓝 0))
    {lam : ℝ} (hlam : 0 < lam) {Pn : ℕ → ProbabilityMeasure (Path d)}
    (hK : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ F : Vec d → ℝ, Measurable F →
      (∃ B, ∀ y, |F y| ≤ B) → (∀ y, R < ‖y‖ → F y = 0) →
        |occ (Pn n : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal)
    {xs : ℕ → Vec d} {x : Vec d} (hx : Tendsto xs atTop (𝓝 x))
    (hPn : ∀ n, SolvesMPLaw (External.Draft.svGenerator (As n) (bs n))
      (Measure.dirac (xs n)) (Pn n : Measure (Path d)))
    {P : ProbabilityMeasure (Path d)} (hP : MapClusterPt P atTop Pn) :
    SolvesMPLaw (External.Draft.svGenerator A b) (Measure.dirac x) (P : Measure (Path d)) := by
  refine ⟨inferInstance, ?_, fun f hf hc s t hst B hB => ?_⟩
  · -- the initial law
    have hm0 : Measurable (pathPosition (d := d) 0) := measurable_pathPosition 0
    have : IsProbabilityMeasure ((P : Measure (Path d)).map (pathPosition 0)) :=
      ⟨by rw [Measure.map_apply hm0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    rw [integral_map hm0.aemeasurable φ.continuous.aestronglyMeasurable, integral_dirac]
    let g0 : C(Path d, Vec d) := ⟨fun η => η 0, continuous_eval_const (0 : ℝ≥0)⟩
    let Φ : Path d →ᵇ ℝ := φ.compContinuous g0 - BoundedContinuousFunction.const _ (φ x)
    have hΦ : ∀ η, Φ η = φ (η 0) - φ x := fun η => rfl
    have hi : ∀ Q : Measure (Path d), IsFiniteMeasure Q →
        Integrable (fun η : Path d => φ (η 0)) Q := fun Q _ => (φ.compContinuous g0).integrable _
    have hn : ∀ n, ∫ η, Φ η ∂(Pn n : Measure (Path d)) = φ (xs n) - φ x := by
      intro n
      have h0 : ∫ η, φ (η 0) ∂(Pn n : Measure (Path d)) = φ (xs n) := by
        have h1 := integral_map hm0.aemeasurable φ.continuous.aestronglyMeasurable
          (μ := (Pn n : Measure (Path d)))
        rw [(hPn n).2.1, integral_dirac] at h1
        exact h1.symm
      simp_rw [hΦ]
      rw [integral_sub (hi _ inferInstance) (integrable_const _), integral_const,
        probReal_univ, one_smul, h0]
    have hlim0 : Tendsto (fun n => ∫ η, Φ η ∂(Pn n : Measure (Path d))) atTop (𝓝 0) := by
      simp_rw [hn]
      have := ((φ.continuous.tendsto x).comp hx).sub_const (φ x)
      simpa using this
    have h := integral_eq_zero_of_mapClusterPt hP Φ hlim0
    simp_rw [hΦ] at h
    rw [integral_sub (hi _ inferInstance) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_eq_zero] at h
    exact h
  · -- the martingale identity
    obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
    have hm0 : 0 ≤ m := hm.nonneg
    have hfb : ∀ y, |f y| ≤ m := hm.abs_le
    obtain ⟨R, hR⟩ : ∃ R : ℝ, tsupport f ⊆ closedBall 0 R :=
      hc.isCompact.isBounded.subset_closedBall 0
    obtain ⟨C, hC0, hKn⟩ := hK (R + 1)
    have hKR : ∀ n, ∀ F : Vec d → ℝ, Measurable F → (∃ B, ∀ y, |F y| ≤ B) →
        (∀ y, R < ‖y‖ → F y = 0) →
          |occ (Pn n : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal :=
      fun n F hF hFb hFR => hKn n F hF hFb fun y hy => hFR y (by linarith)
    have hKP : ∀ F : Vec d → ℝ, Measurable F → (∃ B, ∀ y, |F y| ≤ B) →
        (∀ y, R < ‖y‖ → F y = 0) →
          |occ (P : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal :=
      fun F hF ⟨_, hB⟩ hFR => abs_occ_le_of_mapClusterPt_ball hlam hp1 hptop hP hC0 hKn hF hB hFR
    -- the second-order part
    set L0 := External.Draft.svGenerator A 0 f with hL0
    have hL0c : Continuous L0 := continuous_svGenerator_zero hA hm
    obtain ⟨C0, hC0b⟩ := hL0c.bounded_above_of_compact_support
      (hasCompactSupport_svGenerator (A := A) (b := 0) hc)
    have hC0b' : ∀ y, |L0 y| ≤ C0 := fun y => by simpa only [Real.norm_eq_abs] using hC0b y
    have hLf : ∀ c : Vec d → Vec d,
        External.Draft.svGenerator A c f = fun y => L0 y + driftPart c f y := fun c => by
      funext y
      exact svGenerator_eq_add_driftPart A c f y
    have hGm : ∀ c : Vec d → Vec d, Measurable c → Measurable fun y => L0 y + driftPart c f y :=
      fun c hc' => hL0c.measurable.add (measurable_driftPart hc' hm)
    have hGb : ∀ c : Vec d → Vec d, (∀ y i, |c y i| ≤ Λ) →
        ∀ y, |L0 y + driftPart c f y| ≤ C0 + d * (Λ * m) :=
      fun c hcb y => (abs_add_le _ _).trans (add_le_add (hC0b' y) (abs_driftPart_le hcb hm y))
    -- continuous approximations of the drift
    have hbi : ∀ i, Measurable fun y => b y i := fun i => (measurable_pi_apply i).comp hb
    choose gs hgsu hgsb hgsL using fun i =>
      exists_uniformContinuous_approx (hbi i) (fun y => hbb y i) hptop
    set g : ℕ → Vec d → Vec d := fun k y i => gs i k y with hgdef
    have hgc : ∀ k i, Continuous fun y => g k y i := fun k i => (hgsu i k).continuous
    have hgm : ∀ k, Measurable (g k) := fun k =>
      measurable_pi_iff.mpr fun i => (hgc k i).measurable
    have hgb : ∀ k y i, |g k y i| ≤ Λ := fun k y i => hgsb i k y
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : Vec d) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hfinite : ∀ F : Vec d → ℝ, Measurable F → ∀ B : ℝ, (∀ y, |F y| ≤ B) →
        eLpNorm F p (volume.restrict (closedBall 0 R)) ≠ ∞ := fun F hF B hB =>
      (MemLp.of_bound hF.aestronglyMeasurable B
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)).eLpNorm_ne_top
    set ε : ℕ → ℝ := fun k => ∑ i,
      (eLpNorm (fun y => b y i - g k y i) p (volume.restrict (closedBall 0 R))).toReal with hεdef
    have hε0 : ∀ k, 0 ≤ ε k := fun k => Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
    have hεlim : ∀ δ > 0, ∃ k, ε k ≤ δ := by
      intro δ hδ
      obtain ⟨k, hk⟩ := exists_nat_gt (max R (d / δ))
      refine ⟨k, ?_⟩
      have hkR : R ≤ k := (le_max_left _ _).trans hk.le
      have hterm : ∀ i, (eLpNorm (fun y => b y i - g k y i) p
          (volume.restrict (closedBall 0 R))).toReal ≤ 1 / ((k : ℝ) + 1) := by
        intro i
        have h1 : eLpNorm (fun y => b y i - g k y i) p (volume.restrict (closedBall 0 R)) ≤
            ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
          refine (eLpNorm_mono_measure _
            (Measure.restrict_mono (closedBall_subset_closedBall hkR) le_rfl)).trans ?_
          refine (eLpNorm_mono ((hbi i).sub (hgc k i).measurable).aestronglyMeasurable
            fun y => ?_).trans (hgsL i k)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
          exact le_rfl
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        rwa [ENNReal.toReal_ofReal (by positivity)] at h2
      calc ε k ≤ ∑ _i : Fin d, 1 / ((k : ℝ) + 1) := Finset.sum_le_sum fun i _ => hterm i
        _ = d / ((k : ℝ) + 1) := by simp [div_eq_mul_inv]
        _ ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h3 : d / δ < k := (le_max_right _ _).trans_lt hk
          rw [div_lt_iff₀ hδ] at h3
          nlinarith
    set δn : ℕ → ℝ := fun n => ∑ i,
      (eLpNorm (fun y => bs n y i - b y i) p (volume.restrict (closedBall 0 R))).toReal
      with hδdef
    have hδlim : Tendsto δn atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim R i)
      simp only [ENNReal.toReal_zero, Finset.sum_const_zero, Function.comp_apply] at h
      exact h
    -- the limiting generator
    have hLm : Measurable (External.Draft.svGenerator A b f) := by rw [hLf b]; exact hGm b hb
    have hLb : ∀ y, |External.Draft.svGenerator A b f y| ≤ C0 + d * (Λ * m) := by
      rw [hLf b]; exact hGb b hbb
    simp_rw [compensatedTest_sub_eq_mpFunctional' hLm hLb]
    have hΨi : Integrable (mpFunctional f (External.Draft.svGenerator A b f) s t)
        (P : Measure (Path d)) :=
      (integrable_const _).mono' (measurable_mpFunctional hf.continuous hLm s t).aestronglyMeasurable
        (Eventually.of_forall fun η => by
          rw [Real.norm_eq_abs]; exact abs_mpFunctional_le hfb hLb hst η)
    refine setIntegral_eq_zero_of_continuous_weights hΨi (fun H hH => ?_) hB
    set K : ℝ := ‖H‖ * (Real.exp (lam * t) * (C * m)) with hKdef
    have hK0 : 0 ≤ K := by positivity
    have key : ∀ k, |∫ η, H η * mpFunctional f (External.Draft.svGenerator A b f) s t η
        ∂(P : Measure (Path d))| ≤ 2 * (K * ε k) := by
      intro k
      have hGkc : Continuous fun y => L0 y + driftPart (g k) f y :=
        hL0c.add (continuous_driftPart (hgc k) hm)
      have hGkm := hGm (g k) (hgm k)
      have hGkb := hGb (g k) (hgb k)
      let Φ := mpWeighted hf.continuous hGkc hfb hGkb hst H
      -- along the sequence
      have h1 : ∀ᶠ n in atTop, |∫ η, Φ η ∂(Pn n : Measure (Path d))| ≤ K * (δn n + ε k) := by
        filter_upwards [hAs R] with n hn
        have hAeq : External.Draft.svGenerator (As n) (bs n) f =
            fun y => L0 y + driftPart (bs n) f y := by
          rw [svGenerator_congr_tsupport (bs n) (fun y hy => hn y (by
            have := hR hy
            rwa [mem_closedBall, dist_zero_right] at this)), hLf]
        have hLnm := hGm (bs n) (hbs n)
        have hLnb := hGb (bs n) (hbsb n)
        have hMP : ∫ η, H η * mpFunctional f (fun y => L0 y + driftPart (bs n) f y) s t η
            ∂(Pn n : Measure (Path d)) = 0 := by
          refine integral_mul_eq_zero_of_setIntegral_eq_zero ((pathFiltration d).le s)
            ((integrable_const _).mono'
              (measurable_mpFunctional hf.continuous hLnm s t).aestronglyMeasurable
              (Eventually.of_forall fun η => by
                rw [Real.norm_eq_abs]; exact abs_mpFunctional_le hfb hLnb hst η))
            hH (C := ‖H‖) (fun η => by rw [← Real.norm_eq_abs]; exact H.norm_coe_le_norm η)
            fun B' hB' => ?_
          have h0 := (hPn n).2.2 f hf hc s t hst B' hB'
          have hLnm' : Measurable (External.Draft.svGenerator (As n) (bs n) f) := by
            rw [hAeq]; exact hLnm
          have hLnb' : ∀ y, |External.Draft.svGenerator (As n) (bs n) f y| ≤
              C0 + d * (Λ * m) := by
            rw [hAeq]; exact hLnb
          simp_rw [compensatedTest_sub_eq_mpFunctional' hLnm' hLnb'] at h0
          rw [hAeq] at h0
          exact h0
        set cn : Vec d → Vec d := fun z i => bs n z i - g k z i with hcn
        have hcnm : Measurable cn := measurable_pi_iff.mpr fun i =>
          ((measurable_pi_apply i).comp (hbs n)).sub (hgc k i).measurable
        have hcnb : ∀ y i, |cn y i| ≤ 2 * Λ := fun y i =>
          (abs_sub _ _).trans (by linarith [hbsb n y i, hgb k y i])
        have hpw : ∀ η, Φ η = H η * mpFunctional f (fun y => L0 y + driftPart (bs n) f y) s t η +
            H η * ∫ u in (s : ℝ)..(t : ℝ), driftPart cn f (η u.toNNReal) := by
          intro η
          rw [mpWeighted_apply, ← mul_add]
          congr 1
          have e1 := mpFunctional_sub_mpFunctional (f := f) hGkm hLnm hGkb hLnb s t η
          have e2 : (∫ u in (s : ℝ)..(t : ℝ), ((L0 (η u.toNNReal) +
              driftPart (bs n) f (η u.toNNReal)) - (L0 (η u.toNNReal) +
              driftPart (g k) f (η u.toNNReal)))) =
              ∫ u in (s : ℝ)..(t : ℝ), driftPart cn f (η u.toNNReal) :=
            intervalIntegral.integral_congr fun u _ => by
              rw [show ∀ a b c : ℝ, (a + b) - (a + c) = b - c from fun a b c => by ring,
                driftPart_sub]
          rw [e2] at e1
          linarith
        have hint1 := integrable_mul_mpFunctional (Q := (Pn n : Measure (Path d)))
          hf.continuous hfb hLnm hLnb hst H
        have hint2 := integrable_mul_timeIntegral (Q := (Pn n : Measure (Path d)))
          (measurable_driftPart hcnm hm) (abs_driftPart_le hcnb hm) hst H
        have heqn : ∫ η, Φ η ∂(Pn n : Measure (Path d)) = ∫ η, H η *
            (∫ u in (s : ℝ)..(t : ℝ), driftPart cn f (η u.toNNReal)) ∂(Pn n : Measure (Path d)) := by
          simp_rw [hpw]
          rw [integral_add hint1 hint2, hMP, zero_add]
        rw [heqn]
        refine (abs_integral_mul_timeIntegral_driftPart_le hlam hp1 hC0 (hKR n) hcnm hcnb hm hR
          H hst).trans ?_
        have htri : ∑ i, (eLpNorm (fun y => cn y i) p
            (volume.restrict (closedBall 0 R))).toReal ≤ δn n + ε k := by
          rw [hδdef, hεdef, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have hm1 : Measurable fun y => bs n y i - b y i :=
            ((measurable_pi_apply i).comp (hbs n)).sub (hbi i)
          have hm2 : Measurable fun y => b y i - g k y i := (hbi i).sub (hgc k i).measurable
          have hfin1 := hfinite _ hm1 (2 * Λ) fun y =>
            (abs_sub _ _).trans (by linarith [hbsb n y i, hbb y i])
          have hfin2 := hfinite _ hm2 (2 * Λ) fun y =>
            (abs_sub _ _).trans (by linarith [hbb y i, hgb k y i])
          have heq : (fun y => cn y i) =
              (fun y => bs n y i - b y i) + (fun y => b y i - g k y i) := by
            funext y
            simp only [hcn, Pi.add_apply]
            ring
          rw [heq]
          exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
            (eLpNorm_add_le hp1)).trans (ENNReal.toReal_add hfin1 hfin2).le
        calc ‖H‖ * (Real.exp (lam * t) * (C * (m * ∑ i, (eLpNorm (fun y => cn y i) p
              (volume.restrict (closedBall 0 R))).toReal)))
            = K * ∑ i, (eLpNorm (fun y => cn y i) p
              (volume.restrict (closedBall 0 R))).toReal := by rw [hKdef]; ring
          _ ≤ K * (δn n + ε k) := mul_le_mul_of_nonneg_left htri hK0
      -- at the cluster point
      have h2 : |∫ η, Φ η ∂(P : Measure (Path d))| ≤ K * ε k := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        have hev : ∀ᶠ n in atTop, K * δn n ≤ δ := by
          have h := hδlim.const_mul K
          rw [mul_zero] at h
          exact h.eventually (Iic_mem_nhds hδ)
        refine abs_integral_le_of_mapClusterPt hP Φ ((h1.and hev).mono fun n hn => ?_)
        rw [mul_add] at hn
        linarith [hn.1, hn.2]
      set c' : Vec d → Vec d := fun z i => b z i - g k z i with hc'
      have hc'm : Measurable c' := measurable_pi_iff.mpr fun i =>
        (hbi i).sub (hgc k i).measurable
      have hc'b : ∀ y i, |c' y i| ≤ 2 * Λ := fun y i =>
        (abs_sub _ _).trans (by linarith [hbb y i, hgb k y i])
      have hpw' : ∀ η, H η * mpFunctional f (External.Draft.svGenerator A b f) s t η =
          Φ η - H η * ∫ u in (s : ℝ)..(t : ℝ), driftPart c' f (η u.toNNReal) := by
        intro η
        rw [mpWeighted_apply, ← mul_sub]
        congr 1
        have e1 := mpFunctional_sub_mpFunctional (f := f) hGkm hLm hGkb hLb s t η
        have e2 : (∫ u in (s : ℝ)..(t : ℝ), (External.Draft.svGenerator A b f (η u.toNNReal) -
            (L0 (η u.toNNReal) + driftPart (g k) f (η u.toNNReal)))) =
            ∫ u in (s : ℝ)..(t : ℝ), driftPart c' f (η u.toNNReal) :=
          intervalIntegral.integral_congr fun u _ => by
            rw [svGenerator_eq_add_driftPart,
              show ∀ a b c : ℝ, (a + b) - (a + c) = b - c from fun a b c => by ring,
              driftPart_sub]
        rw [e2] at e1
        linarith
      have hintP2 := integrable_mul_timeIntegral (Q := (P : Measure (Path d)))
        (measurable_driftPart hc'm hm) (abs_driftPart_le hc'b hm) hst H
      have heqP : ∫ η, H η * mpFunctional f (External.Draft.svGenerator A b f) s t η
          ∂(P : Measure (Path d)) = ∫ η, Φ η ∂(P : Measure (Path d)) - ∫ η, H η *
            (∫ u in (s : ℝ)..(t : ℝ), driftPart c' f (η u.toNNReal)) ∂(P : Measure (Path d)) := by
        simp_rw [hpw']
        exact integral_sub (Φ.integrable _) hintP2
      have h3 := abs_integral_mul_timeIntegral_driftPart_le hlam hp1 hC0 hKP hc'm hc'b hm hR H hst
      have h3' : ‖H‖ * (Real.exp (lam * t) * (C * (m * ∑ i, (eLpNorm (fun y => c' y i) p
          (volume.restrict (closedBall 0 R))).toReal))) = K * ε k := by
        rw [hKdef, hεdef]; ring
      rw [heqP]
      calc _ ≤ |∫ η, Φ η ∂(P : Measure (Path d))| + |∫ η, H η *
            (∫ u in (s : ℝ)..(t : ℝ), driftPart c' f (η u.toNNReal)) ∂(P : Measure (Path d))| :=
            abs_sub _ _
        _ ≤ K * ε k + K * ε k := add_le_add h2 (h3.trans_eq h3')
        _ = 2 * (K * ε k) := by ring
    by_contra hne
    set X := |∫ η, H η * mpFunctional f (External.Draft.svGenerator A b f) s t η
      ∂(P : Measure (Path d))| with hX
    have hXpos : 0 < X := abs_pos.mpr hne
    obtain ⟨k, hk⟩ := hεlim (X / (4 * (K + 1))) (by positivity)
    have hk' : ε k * (4 * (K + 1)) ≤ X := (le_div_iff₀ (by positivity)).mp hk
    have hkey := key k
    have hKe : 0 ≤ K * ε k := mul_nonneg hK0 (hε0 k)
    nlinarith

/-- Occupation bounds holding eventually along a sequence pass to weak cluster points. -/
theorem abs_occ_le_of_mapClusterPt' {lam : ℝ} (hlam : 0 < lam) {F : Vec d → ℝ}
    (hF : Continuous F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) {P : ProbabilityMeasure (Path d)}
    {Pn : ℕ → ProbabilityMeasure (Path d)} (hP : MapClusterPt P atTop Pn) {c : ℝ}
    (hn : ∀ᶠ n in atTop, |occ (Pn n : Measure (Path d)) lam F| ≤ c) :
    |occ (P : Measure (Path d)) lam F| ≤ c := by
  let Φ : Path d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨occFun lam F, continuous_occFun hlam hF hC⟩ (2 * (C / lam)) (fun γ ζ => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := abs_occFun_le hlam hC γ
      have h2 := abs_occFun_le hlam hC ζ
      exact (abs_sub _ _).trans (by linarith))
  have hΦ : ∀ γ, Φ γ = occFun lam F γ := fun γ => rfl
  have h := abs_integral_le_of_mapClusterPt hP Φ (c := c) (hn.mono fun n hn' => by
    simp_rw [hΦ]
    rw [← occ_eq_integral_occFun hlam hF hC]
    exact hn')
  simp_rw [hΦ] at h
  rw [occ_eq_integral_occFun hlam hF hC]
  exact h

/-- Krylov bounds on functions vanishing outside a ball, holding eventually along a sequence,
pass to weak cluster points. -/
theorem abs_occ_le_of_mapClusterPt_ball' {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hptop : p ≠ ∞) {Pn : ℕ → ProbabilityMeasure (Path d)} {P : ProbabilityMeasure (Path d)}
    (hP : MapClusterPt P atTop Pn) {R C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ᶠ n in atTop, ∀ F : Vec d → ℝ, Measurable F → (∃ B, ∀ y, |F y| ≤ B) →
      (∀ y, R + 1 < ‖y‖ → F y = 0) →
        |occ (Pn n : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal)
    {F : Vec d → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (hFR : ∀ y, R < ‖y‖ → F y = 0) :
    |occ (P : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal := by
  refine abs_occ_le_of_continuous_bound_ball hlam _ hp1 hptop hC (lt_add_one R)
    (fun G hG hGR => ?_) hF hB hFR
  have hGc : HasCompactSupport G :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (R + 1)) fun y hy => hGR y (by
      rw [mem_closedBall, dist_zero_right] at hy
      exact (not_le.mp hy).le)
  obtain ⟨BG, hBG⟩ := hG.bounded_above_of_compact_support hGc
  have hBG' : ∀ y, |G y| ≤ BG := fun y => by simpa only [Real.norm_eq_abs] using hBG y
  exact abs_occ_le_of_mapClusterPt' hlam hG hBG' hP (hK.mono fun n hn =>
    hn G hG.measurable ⟨BG, hBG'⟩ fun y hy => hGR y hy.le)

/-- Weak cluster points of solutions of martingale problems whose drifts converge in `Lᵖ` on
balls solve the limiting martingale problem, under Krylov bounds on each ball uniform along the
sequence, with a discount rate that may depend on the ball. -/
theorem solvesMPLaw_of_mapClusterPt_drift_local {A : Vec d → Mat d} (hA : Continuous A)
    {As : ℕ → Vec d → Mat d} (hAs : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ y, ‖y‖ ≤ R → As n y = A y)
    {b : Vec d → Vec d} (hb : Measurable b) {bs : ℕ → Vec d → Vec d}
    (hbs : ∀ n, Measurable (bs n)) {Λ : ℝ} (hbb : ∀ y i, |b y i| ≤ Λ)
    (hbsb : ∀ n y i, |bs n y i| ≤ Λ)
    (hlim : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ R : ℝ, ∀ i, Tendsto (fun n =>
      eLpNorm (fun y => bs n y i - b y i) p (volume.restrict (closedBall 0 R))) atTop (𝓝 0))
    {Pn : ℕ → ProbabilityMeasure (Path d)}
    (hK : ∀ R : ℝ, ∃ lam : ℝ, 0 < lam ∧ ∃ p : ℝ≥0∞, 1 ≤ p ∧ p ≠ ∞ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ F : Vec d → ℝ, Measurable F → (∃ B, ∀ y, |F y| ≤ B) →
        (∀ y, R < ‖y‖ → F y = 0) →
          |occ (Pn n : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal)
    {xs : ℕ → Vec d} {x : Vec d} (hx : Tendsto xs atTop (𝓝 x))
    (hPn : ∀ n, SolvesMPLaw (External.Draft.svGenerator (As n) (bs n))
      (Measure.dirac (xs n)) (Pn n : Measure (Path d)))
    {P : ProbabilityMeasure (Path d)} (hP : MapClusterPt P atTop Pn) :
    SolvesMPLaw (External.Draft.svGenerator A b) (Measure.dirac x) (P : Measure (Path d)) := by
  refine ⟨inferInstance, ?_, fun f hf hc s t hst B hB => ?_⟩
  · -- the initial law
    have hm0 : Measurable (pathPosition (d := d) 0) := measurable_pathPosition 0
    have : IsProbabilityMeasure ((P : Measure (Path d)).map (pathPosition 0)) :=
      ⟨by rw [Measure.map_apply hm0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    rw [integral_map hm0.aemeasurable φ.continuous.aestronglyMeasurable, integral_dirac]
    let g0 : C(Path d, Vec d) := ⟨fun η => η 0, continuous_eval_const (0 : ℝ≥0)⟩
    let Φ : Path d →ᵇ ℝ := φ.compContinuous g0 - BoundedContinuousFunction.const _ (φ x)
    have hΦ : ∀ η, Φ η = φ (η 0) - φ x := fun η => rfl
    have hi : ∀ Q : Measure (Path d), IsFiniteMeasure Q →
        Integrable (fun η : Path d => φ (η 0)) Q := fun Q _ => (φ.compContinuous g0).integrable _
    have hn : ∀ n, ∫ η, Φ η ∂(Pn n : Measure (Path d)) = φ (xs n) - φ x := by
      intro n
      have h0 : ∫ η, φ (η 0) ∂(Pn n : Measure (Path d)) = φ (xs n) := by
        have h1 := integral_map hm0.aemeasurable φ.continuous.aestronglyMeasurable
          (μ := (Pn n : Measure (Path d)))
        rw [(hPn n).2.1, integral_dirac] at h1
        exact h1.symm
      simp_rw [hΦ]
      rw [integral_sub (hi _ inferInstance) (integrable_const _), integral_const,
        probReal_univ, one_smul, h0]
    have hlim0 : Tendsto (fun n => ∫ η, Φ η ∂(Pn n : Measure (Path d))) atTop (𝓝 0) := by
      simp_rw [hn]
      have := ((φ.continuous.tendsto x).comp hx).sub_const (φ x)
      simpa using this
    have h := integral_eq_zero_of_mapClusterPt hP Φ hlim0
    simp_rw [hΦ] at h
    rw [integral_sub (hi _ inferInstance) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_eq_zero] at h
    exact h
  · -- the martingale identity
    obtain ⟨m, hm⟩ := (allDerivBounded_of_hasCompactSupport hf hc).boundedC2
    have hm0 : 0 ≤ m := hm.nonneg
    have hfb : ∀ y, |f y| ≤ m := hm.abs_le
    obtain ⟨R, hR⟩ : ∃ R : ℝ, tsupport f ⊆ closedBall 0 R :=
      hc.isCompact.isBounded.subset_closedBall 0
    obtain ⟨lam, hlam, p, hp1, hptop, C, hC0, hKn⟩ := hK (R + 1)
    have hKR : ∀ᶠ n in atTop, ∀ F : Vec d → ℝ, Measurable F → (∃ B, ∀ y, |F y| ≤ B) →
        (∀ y, R < ‖y‖ → F y = 0) →
          |occ (Pn n : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal :=
      hKn.mono fun n hn F hF hFb hFR => hn F hF hFb fun y hy => hFR y (by linarith)
    have hKP : ∀ F : Vec d → ℝ, Measurable F → (∃ B, ∀ y, |F y| ≤ B) →
        (∀ y, R < ‖y‖ → F y = 0) →
          |occ (P : Measure (Path d)) lam F| ≤ C * (eLpNorm F p volume).toReal :=
      fun F hF ⟨_, hB⟩ hFR => abs_occ_le_of_mapClusterPt_ball' hlam hp1 hptop hP hC0 hKn hF hB hFR
    -- the second-order part
    set L0 := External.Draft.svGenerator A 0 f with hL0
    have hL0c : Continuous L0 := continuous_svGenerator_zero hA hm
    obtain ⟨C0, hC0b⟩ := hL0c.bounded_above_of_compact_support
      (hasCompactSupport_svGenerator (A := A) (b := 0) hc)
    have hC0b' : ∀ y, |L0 y| ≤ C0 := fun y => by simpa only [Real.norm_eq_abs] using hC0b y
    have hLf : ∀ c : Vec d → Vec d,
        External.Draft.svGenerator A c f = fun y => L0 y + driftPart c f y := fun c => by
      funext y
      exact svGenerator_eq_add_driftPart A c f y
    have hGm : ∀ c : Vec d → Vec d, Measurable c → Measurable fun y => L0 y + driftPart c f y :=
      fun c hc' => hL0c.measurable.add (measurable_driftPart hc' hm)
    have hGb : ∀ c : Vec d → Vec d, (∀ y i, |c y i| ≤ Λ) →
        ∀ y, |L0 y + driftPart c f y| ≤ C0 + d * (Λ * m) :=
      fun c hcb y => (abs_add_le _ _).trans (add_le_add (hC0b' y) (abs_driftPart_le hcb hm y))
    -- continuous approximations of the drift
    have hbi : ∀ i, Measurable fun y => b y i := fun i => (measurable_pi_apply i).comp hb
    choose gs hgsu hgsb hgsL using fun i =>
      exists_uniformContinuous_approx (hbi i) (fun y => hbb y i) hptop
    set g : ℕ → Vec d → Vec d := fun k y i => gs i k y with hgdef
    have hgc : ∀ k i, Continuous fun y => g k y i := fun k i => (hgsu i k).continuous
    have hgm : ∀ k, Measurable (g k) := fun k =>
      measurable_pi_iff.mpr fun i => (hgc k i).measurable
    have hgb : ∀ k y i, |g k y i| ≤ Λ := fun k y i => hgsb i k y
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : Vec d) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hfinite : ∀ F : Vec d → ℝ, Measurable F → ∀ B : ℝ, (∀ y, |F y| ≤ B) →
        eLpNorm F p (volume.restrict (closedBall 0 R)) ≠ ∞ := fun F hF B hB =>
      (MemLp.of_bound hF.aestronglyMeasurable B
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)).eLpNorm_ne_top
    set ε : ℕ → ℝ := fun k => ∑ i,
      (eLpNorm (fun y => b y i - g k y i) p (volume.restrict (closedBall 0 R))).toReal with hεdef
    have hε0 : ∀ k, 0 ≤ ε k := fun k => Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
    have hεlim : ∀ δ > 0, ∃ k, ε k ≤ δ := by
      intro δ hδ
      obtain ⟨k, hk⟩ := exists_nat_gt (max R (d / δ))
      refine ⟨k, ?_⟩
      have hkR : R ≤ k := (le_max_left _ _).trans hk.le
      have hterm : ∀ i, (eLpNorm (fun y => b y i - g k y i) p
          (volume.restrict (closedBall 0 R))).toReal ≤ 1 / ((k : ℝ) + 1) := by
        intro i
        have h1 : eLpNorm (fun y => b y i - g k y i) p (volume.restrict (closedBall 0 R)) ≤
            ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
          refine (eLpNorm_mono_measure _
            (Measure.restrict_mono (closedBall_subset_closedBall hkR) le_rfl)).trans ?_
          refine (eLpNorm_mono ((hbi i).sub (hgc k i).measurable).aestronglyMeasurable
            fun y => ?_).trans (hgsL i k)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
          exact le_rfl
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        rwa [ENNReal.toReal_ofReal (by positivity)] at h2
      calc ε k ≤ ∑ _i : Fin d, 1 / ((k : ℝ) + 1) := Finset.sum_le_sum fun i _ => hterm i
        _ = d / ((k : ℝ) + 1) := by simp [div_eq_mul_inv]
        _ ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h3 : d / δ < k := (le_max_right _ _).trans_lt hk
          rw [div_lt_iff₀ hδ] at h3
          nlinarith
    set δn : ℕ → ℝ := fun n => ∑ i,
      (eLpNorm (fun y => bs n y i - b y i) p (volume.restrict (closedBall 0 R))).toReal
      with hδdef
    have hδlim : Tendsto δn atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim p hp1 hptop R i)
      simp only [ENNReal.toReal_zero, Finset.sum_const_zero, Function.comp_apply] at h
      exact h
    -- the limiting generator
    have hLm : Measurable (External.Draft.svGenerator A b f) := by rw [hLf b]; exact hGm b hb
    have hLb : ∀ y, |External.Draft.svGenerator A b f y| ≤ C0 + d * (Λ * m) := by
      rw [hLf b]; exact hGb b hbb
    simp_rw [compensatedTest_sub_eq_mpFunctional' hLm hLb]
    have hΨi : Integrable (mpFunctional f (External.Draft.svGenerator A b f) s t)
        (P : Measure (Path d)) :=
      (integrable_const _).mono' (measurable_mpFunctional hf.continuous hLm s t).aestronglyMeasurable
        (Eventually.of_forall fun η => by
          rw [Real.norm_eq_abs]; exact abs_mpFunctional_le hfb hLb hst η)
    refine setIntegral_eq_zero_of_continuous_weights hΨi (fun H hH => ?_) hB
    set K : ℝ := ‖H‖ * (Real.exp (lam * t) * (C * m)) with hKdef
    have hK0 : 0 ≤ K := by positivity
    have key : ∀ k, |∫ η, H η * mpFunctional f (External.Draft.svGenerator A b f) s t η
        ∂(P : Measure (Path d))| ≤ 2 * (K * ε k) := by
      intro k
      have hGkc : Continuous fun y => L0 y + driftPart (g k) f y :=
        hL0c.add (continuous_driftPart (hgc k) hm)
      have hGkm := hGm (g k) (hgm k)
      have hGkb := hGb (g k) (hgb k)
      let Φ := mpWeighted hf.continuous hGkc hfb hGkb hst H
      -- along the sequence
      have h1 : ∀ᶠ n in atTop, |∫ η, Φ η ∂(Pn n : Measure (Path d))| ≤ K * (δn n + ε k) := by
        filter_upwards [hAs R, hKR] with n hn hKRn
        have hAeq : External.Draft.svGenerator (As n) (bs n) f =
            fun y => L0 y + driftPart (bs n) f y := by
          rw [svGenerator_congr_tsupport (bs n) (fun y hy => hn y (by
            have := hR hy
            rwa [mem_closedBall, dist_zero_right] at this)), hLf]
        have hLnm := hGm (bs n) (hbs n)
        have hLnb := hGb (bs n) (hbsb n)
        have hMP : ∫ η, H η * mpFunctional f (fun y => L0 y + driftPart (bs n) f y) s t η
            ∂(Pn n : Measure (Path d)) = 0 := by
          refine integral_mul_eq_zero_of_setIntegral_eq_zero ((pathFiltration d).le s)
            ((integrable_const _).mono'
              (measurable_mpFunctional hf.continuous hLnm s t).aestronglyMeasurable
              (Eventually.of_forall fun η => by
                rw [Real.norm_eq_abs]; exact abs_mpFunctional_le hfb hLnb hst η))
            hH (C := ‖H‖) (fun η => by rw [← Real.norm_eq_abs]; exact H.norm_coe_le_norm η)
            fun B' hB' => ?_
          have h0 := (hPn n).2.2 f hf hc s t hst B' hB'
          have hLnm' : Measurable (External.Draft.svGenerator (As n) (bs n) f) := by
            rw [hAeq]; exact hLnm
          have hLnb' : ∀ y, |External.Draft.svGenerator (As n) (bs n) f y| ≤
              C0 + d * (Λ * m) := by
            rw [hAeq]; exact hLnb
          simp_rw [compensatedTest_sub_eq_mpFunctional' hLnm' hLnb'] at h0
          rw [hAeq] at h0
          exact h0
        set cn : Vec d → Vec d := fun z i => bs n z i - g k z i with hcn
        have hcnm : Measurable cn := measurable_pi_iff.mpr fun i =>
          ((measurable_pi_apply i).comp (hbs n)).sub (hgc k i).measurable
        have hcnb : ∀ y i, |cn y i| ≤ 2 * Λ := fun y i =>
          (abs_sub _ _).trans (by linarith [hbsb n y i, hgb k y i])
        have hpw : ∀ η, Φ η = H η * mpFunctional f (fun y => L0 y + driftPart (bs n) f y) s t η +
            H η * ∫ u in (s : ℝ)..(t : ℝ), driftPart cn f (η u.toNNReal) := by
          intro η
          rw [mpWeighted_apply, ← mul_add]
          congr 1
          have e1 := mpFunctional_sub_mpFunctional (f := f) hGkm hLnm hGkb hLnb s t η
          have e2 : (∫ u in (s : ℝ)..(t : ℝ), ((L0 (η u.toNNReal) +
              driftPart (bs n) f (η u.toNNReal)) - (L0 (η u.toNNReal) +
              driftPart (g k) f (η u.toNNReal)))) =
              ∫ u in (s : ℝ)..(t : ℝ), driftPart cn f (η u.toNNReal) :=
            intervalIntegral.integral_congr fun u _ => by
              rw [show ∀ a b c : ℝ, (a + b) - (a + c) = b - c from fun a b c => by ring,
                driftPart_sub]
          rw [e2] at e1
          linarith
        have hint1 := integrable_mul_mpFunctional (Q := (Pn n : Measure (Path d)))
          hf.continuous hfb hLnm hLnb hst H
        have hint2 := integrable_mul_timeIntegral (Q := (Pn n : Measure (Path d)))
          (measurable_driftPart hcnm hm) (abs_driftPart_le hcnb hm) hst H
        have heqn : ∫ η, Φ η ∂(Pn n : Measure (Path d)) = ∫ η, H η *
            (∫ u in (s : ℝ)..(t : ℝ), driftPart cn f (η u.toNNReal)) ∂(Pn n : Measure (Path d)) := by
          simp_rw [hpw]
          rw [integral_add hint1 hint2, hMP, zero_add]
        rw [heqn]
        refine (abs_integral_mul_timeIntegral_driftPart_le hlam hp1 hC0 hKRn hcnm hcnb hm hR
          H hst).trans ?_
        have htri : ∑ i, (eLpNorm (fun y => cn y i) p
            (volume.restrict (closedBall 0 R))).toReal ≤ δn n + ε k := by
          rw [hδdef, hεdef, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have hm1 : Measurable fun y => bs n y i - b y i :=
            ((measurable_pi_apply i).comp (hbs n)).sub (hbi i)
          have hm2 : Measurable fun y => b y i - g k y i := (hbi i).sub (hgc k i).measurable
          have hfin1 := hfinite _ hm1 (2 * Λ) fun y =>
            (abs_sub _ _).trans (by linarith [hbsb n y i, hbb y i])
          have hfin2 := hfinite _ hm2 (2 * Λ) fun y =>
            (abs_sub _ _).trans (by linarith [hbb y i, hgb k y i])
          have heq : (fun y => cn y i) =
              (fun y => bs n y i - b y i) + (fun y => b y i - g k y i) := by
            funext y
            simp only [hcn, Pi.add_apply]
            ring
          rw [heq]
          exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
            (eLpNorm_add_le hp1)).trans (ENNReal.toReal_add hfin1 hfin2).le
        calc ‖H‖ * (Real.exp (lam * t) * (C * (m * ∑ i, (eLpNorm (fun y => cn y i) p
              (volume.restrict (closedBall 0 R))).toReal)))
            = K * ∑ i, (eLpNorm (fun y => cn y i) p
              (volume.restrict (closedBall 0 R))).toReal := by rw [hKdef]; ring
          _ ≤ K * (δn n + ε k) := mul_le_mul_of_nonneg_left htri hK0
      -- at the cluster point
      have h2 : |∫ η, Φ η ∂(P : Measure (Path d))| ≤ K * ε k := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        have hev : ∀ᶠ n in atTop, K * δn n ≤ δ := by
          have h := hδlim.const_mul K
          rw [mul_zero] at h
          exact h.eventually (Iic_mem_nhds hδ)
        refine abs_integral_le_of_mapClusterPt hP Φ ((h1.and hev).mono fun n hn => ?_)
        rw [mul_add] at hn
        linarith [hn.1, hn.2]
      set c' : Vec d → Vec d := fun z i => b z i - g k z i with hc'
      have hc'm : Measurable c' := measurable_pi_iff.mpr fun i =>
        (hbi i).sub (hgc k i).measurable
      have hc'b : ∀ y i, |c' y i| ≤ 2 * Λ := fun y i =>
        (abs_sub _ _).trans (by linarith [hbb y i, hgb k y i])
      have hpw' : ∀ η, H η * mpFunctional f (External.Draft.svGenerator A b f) s t η =
          Φ η - H η * ∫ u in (s : ℝ)..(t : ℝ), driftPart c' f (η u.toNNReal) := by
        intro η
        rw [mpWeighted_apply, ← mul_sub]
        congr 1
        have e1 := mpFunctional_sub_mpFunctional (f := f) hGkm hLm hGkb hLb s t η
        have e2 : (∫ u in (s : ℝ)..(t : ℝ), (External.Draft.svGenerator A b f (η u.toNNReal) -
            (L0 (η u.toNNReal) + driftPart (g k) f (η u.toNNReal)))) =
            ∫ u in (s : ℝ)..(t : ℝ), driftPart c' f (η u.toNNReal) :=
          intervalIntegral.integral_congr fun u _ => by
            rw [svGenerator_eq_add_driftPart,
              show ∀ a b c : ℝ, (a + b) - (a + c) = b - c from fun a b c => by ring,
              driftPart_sub]
        rw [e2] at e1
        linarith
      have hintP2 := integrable_mul_timeIntegral (Q := (P : Measure (Path d)))
        (measurable_driftPart hc'm hm) (abs_driftPart_le hc'b hm) hst H
      have heqP : ∫ η, H η * mpFunctional f (External.Draft.svGenerator A b f) s t η
          ∂(P : Measure (Path d)) = ∫ η, Φ η ∂(P : Measure (Path d)) - ∫ η, H η *
            (∫ u in (s : ℝ)..(t : ℝ), driftPart c' f (η u.toNNReal)) ∂(P : Measure (Path d)) := by
        simp_rw [hpw']
        exact integral_sub (Φ.integrable _) hintP2
      have h3 := abs_integral_mul_timeIntegral_driftPart_le hlam hp1 hC0 hKP hc'm hc'b hm hR H hst
      have h3' : ‖H‖ * (Real.exp (lam * t) * (C * (m * ∑ i, (eLpNorm (fun y => c' y i) p
          (volume.restrict (closedBall 0 R))).toReal))) = K * ε k := by
        rw [hKdef, hεdef]; ring
      rw [heqP]
      calc _ ≤ |∫ η, Φ η ∂(P : Measure (Path d))| + |∫ η, H η *
            (∫ u in (s : ℝ)..(t : ℝ), driftPart c' f (η u.toNNReal)) ∂(P : Measure (Path d))| :=
            abs_sub _ _
        _ ≤ K * ε k + K * ε k := add_le_add h2 (h3.trans_eq h3')
        _ = 2 * (K * ε k) := by ring
    by_contra hne
    set X := |∫ η, H η * mpFunctional f (External.Draft.svGenerator A b f) s t η
      ∂(P : Measure (Path d))| with hX
    have hXpos : 0 < X := abs_pos.mpr hne
    obtain ⟨k, hk⟩ := hεlim (X / (4 * (K + 1))) (by positivity)
    have hk' : ε k * (4 * (K + 1)) ≤ X := (le_div_iff₀ (by positivity)).mp hk
    have hkey := key k
    have hKe : 0 ≤ K * ε k := mul_nonneg hK0 (hε0 k)
    nlinarith

end EinsteinFull.StroockVaradhan
