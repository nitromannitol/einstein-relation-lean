import EinsteinFull.Frozen.CenteredComplexLp
import EinsteinFull.Calculus.C7UnitInitializationSupport
import EinsteinFull.Calculus.LocalEnergySupport
import EinsteinFull.Calculus.LocalEnergyDomainSupport
import EinsteinFull.Work.W3.GaussianSchwartzBoundsSupport
import EinsteinFull.Work.W3.GaussianConvolutionSupport
import EinsteinFull.Work.W4.ActualHomogeneousGaussianSemigroupProof
import EinsteinFull.Calculus.ComplexHorizontalMeanSupport
import EinsteinFull.Calculus.ComplexLpSupport

/-!
# Gaussian averages controlled by ball averages

The homogenized Gaussian average of a centered field at time `s` is bounded in `L^p` by
the `L^p` norm of its local quadratic averages over Euclidean balls of radius `√t`, for any
`t ≥ s`, at the price of the factor `(t / s) ^ (d / 4)`.

The argument is as follows. The homogenized Gaussian kernel at time `s` is bounded, on a
ball of radius `√t` around any point `x`, by a multiple `(t / s) ^ (d / 2)` of an isotropic
Gaussian of variance proportional to `t` evaluated at `x`. Averaging this bound over the
ball and exchanging the order of integration bounds the kernel average of a nonnegative
function by an isotropic Gaussian average of its ball averages. Cauchy–Schwarz in the
kernel, Jensen's inequality for the probability weight with exponent `p / 2`, and
stationarity then yield the estimate; removing the mean costs at most a factor two.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull

open EinsteinRelation

section BallAverage

variable {d : ℕ}

/-! ### Euclidean balls -/

/-- The Euclidean norm is continuous. -/
theorem ballAvg_continuous_euclideanNorm : Continuous (fun x : Vec d => euclideanNorm x) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- Open Euclidean balls are measurable. -/
theorem ballAvg_measurableSet_ball (x : Vec d) (R : ℝ) :
    MeasurableSet {y : Vec d | euclideanNorm (y - x) < R} :=
  measurableSet_lt (ballAvg_continuous_euclideanNorm.measurable.comp
    (measurable_id.sub measurable_const)) measurable_const

/-- The Euclidean distance is symmetric. -/
theorem ballAvg_euclideanNorm_sub_comm (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem ballAvg_euclideanSq_nonneg (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- The elementary inequality `|x|² ≤ 2 |y|² + 2 |y - x|²`. -/
theorem ballAvg_euclideanSq_le (x y : Vec d) :
    euclideanSq x ≤ 2 * euclideanSq y + 2 * euclideanSq (y - x) := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x j - 2 * y j)]

/-- The volume of the open Euclidean ball of radius `R` centred at the origin. -/
noncomputable def ballVolume (d : ℕ) (R : ℝ) : ℝ≥0∞ :=
  volume {y : Vec d | euclideanNorm y < R}

/-- Every open Euclidean ball of radius `R` has the same volume. -/
theorem volume_euclideanBall_eq (x : Vec d) (R : ℝ) :
    volume {y : Vec d | euclideanNorm (y - x) < R} = ballVolume d R := by
  have h : {y : Vec d | euclideanNorm (y - x) < R} =
      (fun h => h + (-x)) ⁻¹' {y : Vec d | euclideanNorm y < R} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
  rw [h, measure_preimage_add_right]
  rfl

/-- A ball of positive radius has positive finite volume. -/
theorem ballVolume_ne_zero_ne_top {R : ℝ} (hR : 0 < R) :
    ballVolume d R ≠ 0 ∧ ballVolume d R ≠ ⊤ := by
  have h := localSpatialEnergy_window_volume (0 : Vec d) R hR
  simp only [sub_zero] at h
  rw [measureReal_def, ENNReal.toReal_pos_iff] at h
  exact ⟨h.1.ne', h.2.ne⟩

/-! ### The kernel bound -/

/-- The ellipticity constant of the homogenized coefficients is positive. -/
theorem ballAvg_sourceReducedBound_pos (Λ : ℝ) : 0 < sourceReducedBound Λ := by
  unfold sourceReducedBound
  exact mul_pos (Real.exp_pos _) (by nlinarith [sq_nonneg (6 * Λ + 1)])

/-- The constant in the comparison between the homogenized kernel and an isotropic Gaussian. -/
noncomputable def ballKernelConst (d : ℕ) (Λ : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card (Equiv.Perm (Fin d)) : ℝ) * sourceReducedBound Λ ^ d) *
    Real.exp (1 / (2 * sourceReducedBound Λ)) * (2 * sourceReducedBound Λ) ^ ((d : ℝ) / 2)

theorem ballKernelConst_pos (d : ℕ) (Λ : ℝ) : 0 < ballKernelConst d Λ := by
  have hK := ballAvg_sourceReducedBound_pos Λ
  have hc : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin d)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h : 0 < (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * sourceReducedBound Λ ^ d := by
    positivity
  unfold ballKernelConst
  exact mul_pos (mul_pos (Real.sqrt_pos.2 h) (Real.exp_pos _))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- A Gaussian density with positive variance is nonnegative. -/
theorem ballAvg_anisotropicGaussian_nonneg (A : Mat d) {s : ℝ} (hs : 0 < s) (x : Vec d) :
    0 ≤ anisotropicGaussian A s x := by
  unfold anisotropicGaussian
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg
    (mul_pos (mul_pos two_pos Real.pi_pos) hs).le _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le

/-- The isotropic Gaussian density. -/
theorem ballAvg_anisotropicGaussian_one (σ : ℝ) (x : Vec d) :
    anisotropicGaussian (1 : Mat d) σ x =
      (2 * Real.pi * σ) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq x / (2 * σ)) := by
  have h : ∑ j, ∑ k, x j * ((1 : Mat d)⁻¹) j k * x k = euclideanSq x := by
    rw [inv_one]
    unfold euclideanSq dot
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.one_apply]
  unfold anisotropicGaussian
  rw [h, Matrix.det_one, Real.sqrt_one, div_one]

/-- On a ball of radius `√t` around `x`, the homogenized Gaussian kernel at time `s ≤ t` is
bounded by `(t / s) ^ (d / 2)` times an isotropic Gaussian of variance `2 K t` at `x`,
where `K` is the ellipticity constant. -/
theorem anisotropicGaussian_le_isotropic_of_ball {Λ r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) {x y : Vec d}
    (hxy : euclideanNorm (y - x) < Real.sqrt t) :
    anisotropicGaussian (homogenizedCoefficient Q) s y ≤
      ballKernelConst d Λ * (t / s) ^ ((d : ℝ) / 2) *
        anisotropicGaussian (1 : Mat d) (2 * sourceReducedBound Λ * t) x := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hπ := Real.pi_pos
  have hdet := inv_sqrt_det_homogenizedCoefficient_le Q
  have hq1 := (homogenizedCoefficient_inv_quadratic_bounds Q y).1
  have e : dot y ((homogenizedCoefficient Q)⁻¹.mulVec y) =
      ∑ j, ∑ k, y j * ((homogenizedCoefficient Q)⁻¹) j k * y k := by
    unfold dot Matrix.mulVec dotProduct
    simp only [Finset.mul_sum, mul_assoc]
  rw [e] at hq1
  have hY := ballAvg_euclideanSq_nonneg y
  have hx := ballAvg_euclideanSq_le x y
  have hyx : euclideanSq (y - x) < t := by
    have h := hxy
    unfold euclideanNorm at h
    exact (Real.sqrt_lt_sqrt_iff (ballAvg_euclideanSq_nonneg _)).1 h
  unfold ballKernelConst
  rw [ballAvg_anisotropicGaussian_one]
  unfold anisotropicGaussian
  obtain ⟨K, hK, hKdef⟩ : ∃ K, 0 < K ∧ sourceReducedBound Λ = K :=
    ⟨_, ballAvg_sourceReducedBound_pos Λ, rfl⟩
  rw [hKdef] at hdet hq1 ⊢
  -- The exponent: the quadratic form dominates `|y|² / K`, and `|x|² ≤ 2 |y|² + 2 t`.
  have hexp : -(∑ j, ∑ k, y j * ((homogenizedCoefficient Q)⁻¹) j k * y k) / (2 * s) ≤
      1 / (2 * K) + -euclideanSq x / (2 * (2 * K * t)) := by
    have h1 : euclideanSq y / (2 * K * t) ≤
        (∑ j, ∑ k, y j * ((homogenizedCoefficient Q)⁻¹) j k * y k) / (2 * s) := by
      calc euclideanSq y / (2 * K * t) ≤ euclideanSq y / (2 * K * s) :=
            div_le_div_of_nonneg_left hY (by positivity)
              (mul_le_mul_of_nonneg_left hst (by positivity))
        _ = K⁻¹ * euclideanSq y / (2 * s) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hq1 (by positivity)
    have h2 : euclideanSq x / (2 * (2 * K * t)) ≤ euclideanSq y / (2 * K * t) + 1 / (2 * K) := by
      have e2 : euclideanSq y / (2 * K * t) + 1 / (2 * K) =
          (2 * euclideanSq y + 2 * t) / (2 * (2 * K * t)) := by
        rw [div_add_div _ _ (by positivity) (by positivity),
          div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [e2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [neg_div, neg_div]
    linarith
  -- The prefactor: `(2 π s) ^ (-d/2) = (t/s) ^ (d/2) (2K) ^ (d/2) (2 π (2 K t)) ^ (-d/2)`.
  have hpre : (2 * Real.pi * s) ^ (-(d : ℝ) / 2) = (t / s) ^ ((d : ℝ) / 2) *
      (2 * K) ^ ((d : ℝ) / 2) * (2 * Real.pi * (2 * K * t)) ^ (-(d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  calc (2 * Real.pi * s) ^ (-(d : ℝ) / 2) / Real.sqrt (homogenizedCoefficient Q).det *
        Real.exp (-(∑ j, ∑ k, y j * ((homogenizedCoefficient Q)⁻¹) j k * y k) / (2 * s))
      ≤ (2 * Real.pi * s) ^ (-(d : ℝ) / 2) *
          Real.sqrt ((Fintype.card (Equiv.Perm (Fin d)) : ℝ) * K ^ d) *
          (Real.exp (1 / (2 * K)) * Real.exp (-euclideanSq x / (2 * (2 * K * t)))) := by
        rw [div_eq_mul_inv]
        gcongr
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 hexp
    _ = _ := by
        rw [hpre]
        ring

/-- A Gaussian density with positive variance has total mass one. -/
theorem lintegral_ofReal_anisotropicGaussian (A : Mat d) (hA : A.PosDef) {s : ℝ}
    (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal (anisotropicGaussian A s x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_anisotropicGaussian A hA s hs)
    (Filter.Eventually.of_forall (ballAvg_anisotropicGaussian_nonneg A hs)),
    integral_anisotropicGaussian A hA s hs, ENNReal.ofReal_one]

/-! ### Jensen's inequality and averaging over balls -/

/-- Jensen's inequality for the convex power `q ≥ 1` against a weight of total mass one. -/
theorem lintegral_weighted_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw : Measurable w) (hw1 : ∫⁻ a, w a ∂μ = 1)
    {f : α → ℝ≥0∞} (hf : Measurable f) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ a, w a * f a ∂μ) ^ q ≤ ∫⁻ a, w a * f a ^ q ∂μ := by
  have : IsProbabilityMeasure (μ.withDensity w) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hw1]⟩
  have h1 := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hq (μ.withDensity w)
    hf.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, one_div, inv_one,
    ENNReal.rpow_one] at h1
  rw [lintegral_withDensity_eq_lintegral_mul μ hw hf,
    lintegral_withDensity_eq_lintegral_mul μ hw (hf.pow_const q)] at h1
  simp only [Pi.mul_apply] at h1
  exact (ENNReal.le_rpow_inv_iff (by linarith)).1 h1

/-- If a kernel `g` is bounded at every point `y` of a ball of radius `R` around `x` by
`L γ(x)`, then the `g`-average of a nonnegative function is bounded by `L` times the
`γ`-average of its ball averages. -/
theorem lintegral_le_ballAverage {g γ : Vec d → ℝ} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (hγ : Measurable γ)
    (hbound : ∀ x y : Vec d, euclideanNorm (y - x) < R → g y ≤ L * γ x)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, ENNReal.ofReal (g y) * f y ≤
      ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (γ x) *
        ((ballVolume d R)⁻¹ * ∫⁻ y in {y : Vec d | euclideanNorm (y - x) < R}, f y) := by
  obtain ⟨hV0, hVt⟩ := ballVolume_ne_zero_ne_top (d := d) hR
  have hVi : (ballVolume d R)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hV0
  have hE : MeasurableSet {z : Vec d × Vec d | euclideanNorm (z.2 - z.1) < R} :=
    measurableSet_lt (ballAvg_continuous_euclideanNorm.measurable.comp
      (measurable_snd.sub measurable_fst)) measurable_const
  -- The integrand `(x, y) ↦ 1_{|y - x| < R} γ(x) f(y)` on the product.
  let Φ : Vec d × Vec d → ℝ≥0∞ :=
    {z : Vec d × Vec d | euclideanNorm (z.2 - z.1) < R}.indicator
      (fun z => ENNReal.ofReal (γ z.1) * f z.2)
  have hΦ : Measurable Φ :=
    ((ENNReal.measurable_ofReal.comp (hγ.comp measurable_fst)).mul
      (hf.comp measurable_snd)).indicator hE
  -- Pointwise, the kernel at `y` is bounded by the average of `L γ` over the ball around `y`.
  have hpt : ∀ y, ENNReal.ofReal (g y) * f y ≤
      ENNReal.ofReal L * ((ballVolume d R)⁻¹ * ∫⁻ x, Φ (x, y)) := by
    intro y
    have hmeas : MeasurableSet {x : Vec d | euclideanNorm (y - x) < R} :=
      measurableSet_lt (ballAvg_continuous_euclideanNorm.measurable.comp
        (measurable_const.sub measurable_id)) measurable_const
    have hset : volume {x : Vec d | euclideanNorm (y - x) < R} = ballVolume d R := by
      rw [← volume_euclideanBall_eq y R]
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, ballAvg_euclideanNorm_sub_comm]
    have hint : ∫⁻ x, Φ (x, y) =
        ∫⁻ x in {x : Vec d | euclideanNorm (y - x) < R}, ENNReal.ofReal (γ x) * f y := by
      rw [← lintegral_indicator hmeas]
      rfl
    rw [hint]
    calc ENNReal.ofReal (g y) * f y
        = (ballVolume d R)⁻¹ *
            ∫⁻ _ in {x : Vec d | euclideanNorm (y - x) < R}, ENNReal.ofReal (g y) * f y := by
          rw [setLIntegral_const, hset, mul_comm _ (ballVolume d R), ← mul_assoc,
            ENNReal.inv_mul_cancel hV0 hVt, one_mul]
      _ ≤ (ballVolume d R)⁻¹ * ∫⁻ x in {x : Vec d | euclideanNorm (y - x) < R},
            ENNReal.ofReal L * (ENNReal.ofReal (γ x) * f y) := by
          gcongr (ballVolume d R)⁻¹ * ?_
          refine setLIntegral_mono' hmeas fun x hx => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hL]
          gcongr
          exact hbound x y hx
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring
  calc ∫⁻ y, ENNReal.ofReal (g y) * f y
      ≤ ∫⁻ y, ENNReal.ofReal L * ((ballVolume d R)⁻¹ * ∫⁻ x, Φ (x, y)) := lintegral_mono hpt
    _ = ENNReal.ofReal L * ((ballVolume d R)⁻¹ * ∫⁻ y, ∫⁻ x, Φ (x, y)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ hVi]
    _ = ENNReal.ofReal L * ((ballVolume d R)⁻¹ * ∫⁻ x, ∫⁻ y, Φ (x, y)) := by
        congr 2
        exact lintegral_lintegral_swap (f := fun y x => Φ (x, y))
          (hΦ.comp measurable_swap).aemeasurable
    _ = _ := by
        congr 1
        refine (lintegral_const_mul' _ _ hVi).symm.trans (lintegral_congr fun x => ?_)
        have hmeas : MeasurableSet {y : Vec d | euclideanNorm (y - x) < R} :=
          measurableSet_lt (ballAvg_continuous_euclideanNorm.measurable.comp
            (measurable_id.sub measurable_const)) measurable_const
        have hx : ∫⁻ y, Φ (x, y) = ENNReal.ofReal (γ x) *
            ∫⁻ y, {y : Vec d | euclideanNorm (y - x) < R}.indicator f y := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          simp only [Φ, Set.indicator, Set.mem_ofPred_eq]
          split_ifs <;> simp
        rw [← lintegral_indicator hmeas, hx]
        ring

/-! ### Ball averages along the orbit of the environment -/

/-- The mean square of a field over the ball of radius `R` around `x`, along the orbit of
the environment `ω`. -/
noncomputable def ballMeanSq (F : FieldPair d → ℂ) (R : ℝ) (x : Vec d) (ω : FieldPair d) :
    ℝ≥0∞ :=
  (ballVolume d R)⁻¹ * ∫⁻ y in {y : Vec d | euclideanNorm (y - x) < R},
    ‖F (translate y ω)‖ₑ ^ (2 : ℝ)

theorem measurable_orbit_enorm_sq {Λ r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀)
    (F : Lp ℂ 2 (reducedLaw Q)) :
    Measurable (fun z : Vec d × FieldPair d => ‖F (translate z.1 z.2)‖ₑ ^ (2 : ℝ)) :=
  (measurable_enorm.comp ((Lp.stronglyMeasurable F).measurable.comp
    Probability.continuous_translate.measurable)).pow_const _

theorem measurable_ballMeanSq {Λ r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀)
    (F : Lp ℂ 2 (reducedLaw Q)) (R : ℝ) :
    Measurable (fun z : Vec d × FieldPair d => ballMeanSq (F : FieldPair d → ℂ) R z.1 z.2) := by
  have hE : MeasurableSet
      {w : (Vec d × FieldPair d) × Vec d | euclideanNorm (w.2 - w.1.1) < R} :=
    measurableSet_lt (ballAvg_continuous_euclideanNorm.measurable.comp
      (measurable_snd.sub (measurable_fst.comp measurable_fst))) measurable_const
  have hint := ((measurable_orbit_enorm_sq Q F).comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hE
  have heq : (fun z : Vec d × FieldPair d => ballMeanSq (F : FieldPair d → ℂ) R z.1 z.2) =
      fun z => (ballVolume d R)⁻¹ * ∫⁻ y,
        {w : (Vec d × FieldPair d) × Vec d | euclideanNorm (w.2 - w.1.1) < R}.indicator
          (fun w => ‖F (translate w.2 w.1.2)‖ₑ ^ (2 : ℝ)) (z, y) := by
    funext z
    unfold ballMeanSq
    congr 1
    rw [← lintegral_indicator (ballAvg_measurableSet_ball z.1 R)]
    rfl
  rw [heq]
  exact (Measurable.lintegral_prod_right' hint).const_mul _

theorem measurable_orbit_enorm_sq_left {Λ r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀)
    (F : Lp ℂ 2 (reducedLaw Q)) (ω : FieldPair d) :
    Measurable (fun y : Vec d => ‖F (translate y ω)‖ₑ ^ (2 : ℝ)) :=
  (measurable_orbit_enorm_sq Q F).comp measurable_prodMk_right

theorem measurable_ballMeanSq_left {Λ r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀)
    (F : Lp ℂ 2 (reducedLaw Q)) (R : ℝ) (ω : FieldPair d) :
    Measurable (fun x : Vec d => ballMeanSq (F : FieldPair d → ℂ) R x ω) := by
  have hpair : Measurable (fun x : Vec d => (x, ω)) := measurable_prodMk_right
  have h := (measurable_ballMeanSq Q F R).comp hpair
  exact h

/-- For almost every environment, the ball mean square is the square of the root mean
square appearing in the hypothesis of the main estimate. -/
theorem ae_ballMeanSq_eq {Λ r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀)
    (F : Lp ℂ 2 (reducedLaw Q)) {R : ℝ} (hR : 0 < R) (x : Vec d) :
    ∀ᵐ ω ∂(reducedLaw Q), ballMeanSq (F : FieldPair d → ℂ) R x ω =
      ENNReal.ofReal (Real.sqrt
        (⨍ y in {y : Vec d | euclideanNorm (y - x) < R}, ‖F (translate y ω)‖ ^ 2)) ^ (2 : ℝ) := by
  have := reducedLaw_probability Q
  obtain ⟨hV0, hVt⟩ := ballVolume_ne_zero_ne_top (d := d) hR
  have hSv := volume_euclideanBall_eq x R
  have hmS : MeasurableSet {y : Vec d | euclideanNorm (y - x) < R} :=
    measurableSet_lt (ballAvg_continuous_euclideanNorm.measurable.comp
      (measurable_id.sub measurable_const)) measurable_const
  have hum : Measurable (fun ω : FieldPair d => ‖F ω‖ ^ 2) :=
    (Lp.stronglyMeasurable F).measurable.norm.pow_const 2
  have hui : Integrable (fun ω : FieldPair d => ‖F ω‖ ^ 2) (reducedLaw Q) :=
    (Lp.memLp F).integrable_norm_pow two_ne_zero
  filter_upwards [ae_integrableOn_stationary_orbit (reducedLaw_stationary Q) hum hui
    (hSv ▸ hVt)] with ω hω
  have hI : ENNReal.ofReal (∫ y in {y : Vec d | euclideanNorm (y - x) < R},
      ‖F (translate y ω)‖ ^ 2) = ∫⁻ y in {y : Vec d | euclideanNorm (y - x) < R},
        ‖F (translate y ω)‖ₑ ^ (2 : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hω
      (Filter.Eventually.of_forall fun y => sq_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two]
  have hVr : volume.real {y : Vec d | euclideanNorm (y - x) < R} = (ballVolume d R).toReal := by
    rw [measureReal_def, hSv]
  have hpos : 0 < (ballVolume d R).toReal := ENNReal.toReal_pos hV0 hVt
  have hnn : 0 ≤ ⨍ y in {y : Vec d | euclideanNorm (y - x) < R}, ‖F (translate y ω)‖ ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (setIntegral_nonneg hmS fun y _ => sq_nonneg _)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
    Real.sq_sqrt hnn, setAverage_eq, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg), hI, hVr,
    ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hVt]
  rfl

/-- The `L^{p/2}` bound on the ball mean squares, at a fixed centre. -/
theorem lintegral_ballMeanSq_rpow_le {Λ r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀)
    (F : Lp ℂ 2 (reducedLaw Q)) {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p) {B : ℝ≥0∞}
    (hB : ∀ x : Vec d, eLpNorm (fun ω : FieldPair d => Real.sqrt
          (⨍ y in {y : Vec d | euclideanNorm (y - x) < R}, ‖F (translate y ω)‖ ^ 2))
        (ENNReal.ofReal p) (reducedLaw Q) ≤ B) (x : Vec d) :
    ∫⁻ ω, ballMeanSq (F : FieldPair d → ℂ) R x ω ^ (p / 2) ∂(reducedLaw Q) ≤ B ^ p := by
  have hp0 : 0 < p := by linarith
  have h := hB x
  by_cases hm : AEStronglyMeasurable (fun ω : FieldPair d => Real.sqrt
      (⨍ y in {y : Vec d | euclideanNorm (y - x) < R}, ‖F (translate y ω)‖ ^ 2)) (reducedLaw Q)
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp0.le, one_div,
      ENNReal.rpow_inv_le_iff hp0] at h
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
    filter_upwards [ae_ballMeanSq_eq Q F hR x] with ω hω
    simp only [hω]
    rw [← ENNReal.rpow_mul, Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
    congr 1
    ring
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos hp0]
    exact le_top

/-! ### The Gaussian average -/

/-- Cauchy–Schwarz for the Gaussian average: its squared modulus is bounded by the kernel
average of the squared modulus of the field. -/
theorem ae_enorm_gaussianAverage_sq_le (hd : 2 ≤ d) {Λ r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀)
    (s : ℝ) (hs : 0 < s) (F : Lp ℂ 2 (reducedLaw Q)) :
    ∀ᵐ ω ∂(reducedLaw Q), ‖(gaussianAverage hd Q s hs F : FieldPair d → ℂ) ω‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y, ENNReal.ofReal (anisotropicGaussian (homogenizedCoefficient Q) s y) *
        ‖F (translate y ω)‖ₑ ^ (2 : ℝ) := by
  have he := UnitInitialization.coeFn_kernel_average Q
    (homogenizedGaussianKernel Q ⟨0, by omega⟩ s hs 0)
    (by unfold homogenizedGaussianKernel; fun_prop)
    (integrable_homogenizedGaussianKernel Q ⟨0, by omega⟩ s hs 0) F
  have hw := lintegral_ofReal_anisotropicGaussian (homogenizedCoefficient Q)
    (posDef_homogenizedCoefficient Q) hs
  have hgm : Measurable
      (fun y => ENNReal.ofReal (anisotropicGaussian (homogenizedCoefficient Q) s y)) :=
    ENNReal.measurable_ofReal.comp (contDiff_anisotropicGaussian _ s).continuous.measurable
  filter_upwards [he] with ω hω
  have hfm : Measurable (fun y => ‖F (translate y ω)‖ₑ) :=
    (measurable_enorm.comp ((Lp.stronglyMeasurable F).measurable.comp
      Probability.continuous_translate.measurable)).comp measurable_prodMk_right
  calc ‖(gaussianAverage hd Q s hs F : FieldPair d → ℂ) ω‖ₑ ^ (2 : ℝ)
      ≤ (∫⁻ y, ENNReal.ofReal (anisotropicGaussian (homogenizedCoefficient Q) s y) *
          ‖F (translate y ω)‖ₑ) ^ (2 : ℝ) := by
        gcongr
        rw [show (gaussianAverage hd Q s hs F : FieldPair d → ℂ) ω = _ from hω]
        refine (enorm_integral_le_lintegral_enorm _).trans
          (le_of_eq (lintegral_congr fun y => ?_))
        rw [homogenizedGaussianKernel_zero_eq_ofReal, enorm_mul,
          ← ofReal_norm (anisotropicGaussian (homogenizedCoefficient Q) s y : ℂ),
          Complex.norm_real, Real.norm_of_nonneg (ballAvg_anisotropicGaussian_nonneg _ hs y)]
    _ ≤ _ := lintegral_weighted_rpow_le hgm hw hfm one_le_two

/-- Pointwise bound on the `p`-th power of the Gaussian average by a weighted average of ball
mean squares, assuming the kernel is dominated by a multiple of a probability density on
balls of radius `R`. -/
theorem ae_enorm_gaussianAverage_rpow_le (hd : 2 ≤ d) {Λ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ r₀) {p : ℝ} (hp : 2 ≤ p) (F : Lp ℂ 2 (reducedLaw Q))
    {s : ℝ} (hs : 0 < s) {L R : ℝ} (hL0 : 0 ≤ L) (hR : 0 < R) {γ : Vec d → ℝ}
    (hγm : Measurable γ) (hγ1 : ∫⁻ x, ENNReal.ofReal (γ x) = 1)
    (hker : ∀ x y : Vec d, euclideanNorm (y - x) < R →
      anisotropicGaussian (homogenizedCoefficient Q) s y ≤ L * γ x) :
    ∀ᵐ ω ∂(reducedLaw Q),
      ‖(gaussianAverage hd Q s hs F : FieldPair d → ℂ) ω‖ₑ ^ p ≤
        ENNReal.ofReal L ^ (p / 2) * ∫⁻ x, ENNReal.ofReal (γ x) *
          ballMeanSq (F : FieldPair d → ℂ) R x ω ^ (p / 2) := by
  have hq : 1 ≤ p / 2 := by linarith
  have hγm' : Measurable (fun x => ENNReal.ofReal (γ x)) := ENNReal.measurable_ofReal.comp hγm
  filter_upwards [ae_enorm_gaussianAverage_sq_le hd Q s hs F] with ω hω
  have hball : ∫⁻ y, ENNReal.ofReal (anisotropicGaussian (homogenizedCoefficient Q) s y) *
      ‖F (translate y ω)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (γ x) *
        ballMeanSq (F : FieldPair d → ℂ) R x ω :=
    lintegral_le_ballAverage hL0 hR hγm hker (measurable_orbit_enorm_sq_left Q F ω)
  have hJ := lintegral_weighted_rpow_le hγm' hγ1 (measurable_ballMeanSq_left Q F R ω) hq
  calc ‖(gaussianAverage hd Q s hs F : FieldPair d → ℂ) ω‖ₑ ^ p
      = (‖(gaussianAverage hd Q s hs F : FieldPair d → ℂ) ω‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        ring
    _ ≤ (ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (γ x) *
          ballMeanSq (F : FieldPair d → ℂ) R x ω) ^ (p / 2) :=
        ENNReal.rpow_le_rpow (hω.trans hball) (by linarith)
    _ = ENNReal.ofReal L ^ (p / 2) * (∫⁻ x, ENNReal.ofReal (γ x) *
          ballMeanSq (F : FieldPair d → ℂ) R x ω) ^ (p / 2) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
    _ ≤ _ := by
        gcongr ENNReal.ofReal L ^ (p / 2) * ?_

/-- Integrated form of the pointwise bound: after exchanging the integrals, stationarity and
the hypothesis on the ball averages give a bound on the `p`-th moment. -/
theorem lintegral_enorm_gaussianAverage_rpow_le (hd : 2 ≤ d) {Λ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ r₀) {p : ℝ} (hp : 2 ≤ p) (F : Lp ℂ 2 (reducedLaw Q))
    {s : ℝ} (hs : 0 < s) {L R : ℝ} (hL0 : 0 ≤ L) (hR : 0 < R) {γ : Vec d → ℝ}
    (hγm : Measurable γ) (hγ1 : ∫⁻ x, ENNReal.ofReal (γ x) = 1)
    (hker : ∀ x y : Vec d, euclideanNorm (y - x) < R →
      anisotropicGaussian (homogenizedCoefficient Q) s y ≤ L * γ x) {B : ℝ≥0∞} (hBt : B ≠ ⊤)
    (hB : ∀ x : Vec d, eLpNorm (fun ω : FieldPair d => Real.sqrt
          (⨍ y in {y : Vec d | euclideanNorm (y - x) < R}, ‖F (translate y ω)‖ ^ 2))
        (ENNReal.ofReal p) (reducedLaw Q) ≤ B) :
    ∫⁻ ω, ‖(gaussianAverage hd Q s hs F : FieldPair d → ℂ) ω‖ₑ ^ p ∂(reducedLaw Q) ≤
      ENNReal.ofReal L ^ (p / 2) * B ^ p := by
  have := reducedLaw_probability Q
  have hp0 : 0 < p := by linarith
  have hγm' : Measurable (fun x => ENNReal.ofReal (γ x)) := ENNReal.measurable_ofReal.comp hγm
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal L ^ (p / 2) * (∫⁻ x, ENNReal.ofReal (γ x) *
          ballMeanSq (F : FieldPair d → ℂ) R x ω ^ (p / 2)) ∂(reducedLaw Q) :=
        lintegral_mono_ae (ae_enorm_gaussianAverage_rpow_le hd Q hp F hs hL0 hR hγm hγ1 hker)
    _ = ENNReal.ofReal L ^ (p / 2) * ∫⁻ x, ENNReal.ofReal (γ x) *
          ∫⁻ ω, ballMeanSq (F : FieldPair d → ℂ) R x ω ^ (p / 2) ∂(reducedLaw Q) := by
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
        congr 1
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        · exact ((hγm'.comp measurable_snd).mul
            (((measurable_ballMeanSq Q F R).comp measurable_swap).pow_const _)).aemeasurable
    _ ≤ ENNReal.ofReal L ^ (p / 2) * ∫⁻ x, ENNReal.ofReal (γ x) * B ^ p := by
        gcongr with x
        exact lintegral_ballMeanSq_rpow_le Q F hR hp hB x
    _ = _ := by
        rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le hBt), hγ1, one_mul]

/-- The estimate before the removal of the mean. -/
theorem eLpNorm_gaussianAverage_le_of_ball_average (hd : 2 ≤ d) {Λ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ r₀) {p : ℝ} (hp : 2 ≤ p) (F : Lp ℂ 2 (reducedLaw Q))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) {B : ℝ≥0∞}
    (hB : ∀ x : Vec d, eLpNorm (fun ω : FieldPair d => Real.sqrt
          (⨍ y in {y : Vec d | euclideanNorm (y - x) < Real.sqrt t}, ‖F (translate y ω)‖ ^ 2))
        (ENNReal.ofReal p) (reducedLaw Q) ≤ B) :
    eLpNorm (gaussianAverage hd Q s hs F : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
      ENNReal.ofReal (Real.sqrt (ballKernelConst d Λ) * (t / s) ^ ((d : ℝ) / 4)) * B := by
  have := reducedLaw_probability Q
  have hK := ballAvg_sourceReducedBound_pos Λ
  have hkc := ballKernelConst_pos d Λ
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hp0 : 0 < p := by linarith
  have hts : 0 ≤ t / s := div_nonneg ht.le hs.le
  by_cases hBt : B = ⊤
  · rw [hBt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos (Real.sqrt_pos.2 hkc)
      (Real.rpow_pos_of_pos (div_pos ht hs) _))).ne']
    exact le_top
  have hp0' : p ≠ 0 := hp0.ne'
  have hL0 : 0 ≤ ballKernelConst d Λ * (t / s) ^ ((d : ℝ) / 2) :=
    mul_nonneg hkc.le (Real.rpow_nonneg hts _)
  have hint := lintegral_enorm_gaussianAverage_rpow_le hd Q hp F hs hL0 hR
    (contDiff_anisotropicGaussian (1 : Mat d) (2 * sourceReducedBound Λ * t)).continuous.measurable
    (lintegral_ofReal_anisotropicGaussian _ Matrix.PosDef.one (mul_pos (mul_pos two_pos hK) ht))
    (fun x y hxy => anisotropicGaussian_le_isotropic_of_ball Q hs hst hxy) hBt hB
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hp0.le]
  calc _ ≤ (ENNReal.ofReal (ballKernelConst d Λ * (t / s) ^ ((d : ℝ) / 2)) ^ (p / 2) *
          B ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (one_div_nonneg.2 hp0.le)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0', ENNReal.rpow_one,
          show p / 2 * (1 / p) = 1 / 2 by field_simp,
          ENNReal.ofReal_rpow_of_nonneg hL0 (by norm_num)]
        congr 2
        rw [Real.mul_rpow hkc.le (Real.rpow_nonneg hts _), ← Real.rpow_mul hts,
          ← Real.sqrt_eq_rpow]
        congr 2
        ring

/-- The Gaussian average commutes with the removal of the mean. -/
theorem gaussianAverage_centeredComplexLp_eq (hd : 2 ≤ d) {Λ r₀ : ℝ}
    (Q : EnvironmentLaw d Λ r₀) (s : ℝ) (hs : 0 < s) (F : Lp ℂ 2 (reducedLaw Q)) :
    gaussianAverage hd Q s hs (centeredComplexLp Q F) =
      centeredComplexLp Q (gaussianAverage hd Q s hs F) := by
  have := reducedLaw_probability Q
  let G := homogeneousAverageCLM Q (⟨0, by omega⟩ : Fin d) s hs 0
  have hG : ∀ H, G H = gaussianAverage hd Q s hs H := fun H => rfl
  -- The kernel has mass one, so constants are preserved.
  have hmass : (∫ x : Vec d,
      homogenizedGaussianKernel Q (⟨0, by omega⟩ : Fin d) s hs 0 x) = 1 := by
    simp_rw [homogenizedGaussianKernel_zero_eq_ofReal]
    rw [integral_complex_ofReal, integral_anisotropicGaussian _
      (posDef_homogenizedCoefficient Q) s hs, Complex.ofReal_one]
  have hconst : ∀ c : ℂ, gaussianAverage hd Q s hs (Lp.const 2 (reducedLaw Q) c) =
      Lp.const 2 (reducedLaw Q) c := by
    intro c
    unfold gaussianAverage
    simp_rw [complexTranslation_const]
    rw [integral_smul_const, hmass, one_smul]
  -- The average is symmetric, so it preserves the mean.
  have hone : ∀ k : Lp ℂ 2 (reducedLaw Q),
      (∫ ω, k ω * (Lp.const 2 (reducedLaw Q) (1 : ℂ)) ω ∂reducedLaw Q) =
        ∫ ω, k ω ∂reducedLaw Q := by
    intro k
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const (p := 2) (μ := reducedLaw Q) (1 : ℂ)] with ω hω
    rw [hω, Function.const_apply, mul_one]
  have hmean : ∀ h : Lp ℂ 2 (reducedLaw Q),
      (∫ ω, gaussianAverage hd Q s hs h ω ∂reducedLaw Q) = ∫ ω, h ω ∂reducedLaw Q := by
    intro h
    rw [← hone, ← hone]
    have ht := integral_homogeneousAverage_bilinear_transpose Q (⟨0, by omega⟩ : Fin d) s hs 0
      h (Lp.const 2 (reducedLaw Q) 1)
    rw [neg_zero] at ht
    refine ht.trans ?_
    rw [show homogeneousAverage Q (⟨0, by omega⟩ : Fin d) s hs 0
        (Lp.const 2 (reducedLaw Q) 1) = gaussianAverage hd Q s hs
          (Lp.const 2 (reducedLaw Q) 1) from rfl, hconst]
  have hc : ∀ h : Lp ℂ 2 (reducedLaw Q), centeredComplexLp Q h =
      h - Lp.const 2 (reducedLaw Q) (∫ ω, h ω ∂reducedLaw Q) := fun h => rfl
  rw [hc F, hc (gaussianAverage hd Q s hs F), hmean, ← hG, ← hG, map_sub, hG, hG, hconst]

/-- Removing the mean at most doubles an `L^p` norm, `p ≥ 1`. -/
theorem eLpNorm_centeredComplexLp_le {Λ r₀ : ℝ} (Q : EnvironmentLaw d Λ r₀)
    (G : Lp ℂ 2 (reducedLaw Q)) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (centeredComplexLp Q G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) ≤
      2 * eLpNorm (G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) := by
  have := reducedLaw_probability Q
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (lt_of_lt_of_le one_pos h1).ne'
  rw [eLpNorm_congr_ae (coeFn_centeredComplexLp Q G)]
  calc eLpNorm (fun ω => G ω - ∫ ω', G ω' ∂reducedLaw Q) (ENNReal.ofReal p) (reducedLaw Q)
      ≤ eLpNorm (G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) +
          eLpNorm (fun _ : FieldPair d => ∫ ω', G ω' ∂reducedLaw Q) (ENNReal.ofReal p)
            (reducedLaw Q) :=
        eLpNorm_sub_le (f := (G : FieldPair d → ℂ))
          (g := fun _ => ∫ ω', G ω' ∂reducedLaw Q) h1
    _ ≤ eLpNorm (G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) +
          eLpNorm (G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) := by
        gcongr
        rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ,
          ENNReal.one_rpow, mul_one]
        calc _ ≤ ∫⁻ ω, ‖G ω‖ₑ ∂reducedLaw Q := enorm_integral_le_lintegral_enorm _
          _ = eLpNorm (G : FieldPair d → ℂ) 1 (reducedLaw Q) :=
            (eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable G)).symm
          _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le h1
    _ = _ := (two_mul _).symm

end BallAverage

/-- The `L^p` norm, `p ≥ 2`, of the homogenized Gaussian average at time `s` of a centered
field is bounded by `C (t / s) ^ (d / 4)` times any uniform bound `B` on the `L^p` norms of
the root mean squares of the field over Euclidean balls of radius `√t`, for every `t ≥ s`.
The constant depends only on the dimension and on the ellipticity parameter. -/
theorem exists_eLpNorm_gaussianAverage_le_of_ball_average (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (r₀ : ℝ) (Q : EnvironmentLaw d Λ r₀) (p : ℝ), 2 ≤ p →
    ∀ (F : Lp ℂ 2 (reducedLaw Q)) (s t : ℝ) (hs : 0 < s), s ≤ t → ∀ B : ℝ≥0∞,
      (∀ x : Vec d, eLpNorm (fun ω : FieldPair d => Real.sqrt
          (⨍ y in {y : Vec d | euclideanNorm (y - x) < Real.sqrt t}, ‖F (translate y ω)‖ ^ 2))
        (ENNReal.ofReal p) (reducedLaw Q) ≤ B) →
      eLpNorm (gaussianAverage hd Q s hs (centeredComplexLp Q F) : FieldPair d → ℂ)
          (ENNReal.ofReal p) (reducedLaw Q) ≤
        ENNReal.ofReal (C * (t / s) ^ ((d : ℝ) / 4)) * B := by
  have hK := ballKernelConst_pos d Λ
  refine ⟨2 * Real.sqrt (ballKernelConst d Λ), by positivity, ?_⟩
  intro r₀ Q p hp F s t hs hst B hB
  rw [gaussianAverage_centeredComplexLp_eq]
  calc _ ≤ 2 * eLpNorm (gaussianAverage hd Q s hs F : FieldPair d → ℂ) (ENNReal.ofReal p)
          (reducedLaw Q) := eLpNorm_centeredComplexLp_le Q _ (by linarith)
    _ ≤ 2 * (ENNReal.ofReal (Real.sqrt (ballKernelConst d Λ) * (t / s) ^ ((d : ℝ) / 4)) * B) := by
        gcongr
        exact eLpNorm_gaussianAverage_le_of_ball_average hd Q hp F hs hst hB
    _ = _ := by
        rw [mul_assoc 2 (Real.sqrt _), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat, mul_assoc]

end EinsteinFull
