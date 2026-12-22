import EinsteinFull.Work.W3.GaussianConvolutionSupport

/-!
# Gaussian averages of bounded continuous functions

For a positive definite matrix `A`, the anisotropic Gaussian density with covariance `v • A`
averages a bounded continuous complex function `F` around a point `x`. The average is bounded
by any bound of `F`, and it converges to `F x` as the time `v` decreases to zero.
-/

open MeasureTheory EinsteinRelation Set Filter
open scoped Topology

namespace EinsteinFull

variable {d : ℕ}

/-- The anisotropic Gaussian density is nonnegative at every positive time. -/
theorem anisotropicGaussian_nonneg (A : Mat d) {s : ℝ} (hs : 0 < s) (y : Vec d) :
    0 ≤ anisotropicGaussian A s y := by
  unfold anisotropicGaussian
  have h2 : 0 ≤ 2 * Real.pi * s := by positivity
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg h2 _) (Real.sqrt_nonneg _))
    (Real.exp_pos _).le

/-- Diffusive scaling: the density at time `v`, evaluated at `√v • w` and multiplied by the
Jacobian `√v ^ d`, is the density at time one evaluated at `w`. -/
theorem anisotropicGaussian_smul_sqrt (A : Mat d) {v : ℝ} (hv : 0 < v) (w : Vec d) :
    anisotropicGaussian A v (Real.sqrt v • w) * Real.sqrt v ^ d =
      anisotropicGaussian A 1 w := by
  have hq : (∑ j, ∑ k, (Real.sqrt v • w) j * (A⁻¹) j k * (Real.sqrt v • w) k) =
      v * ∑ j, ∑ k, w j * (A⁻¹) j k * w k := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have h := Real.mul_self_sqrt hv.le
    linear_combination (w j * (A⁻¹) j k * w k) * h
  have hp : (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.sqrt v ^ d =
      (2 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
    have h2 : 0 ≤ 2 * Real.pi := by positivity
    rw [mul_one, Real.mul_rpow h2 hv.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hv.le, mul_assoc, ← Real.rpow_add hv]
    have h0 : -(d : ℝ) / 2 + 1 / 2 * d = 0 := by ring
    rw [h0, Real.rpow_zero, mul_one]
  have he (q : ℝ) : -(v * q) / (2 * v) = -q / (2 * 1) := by
    rw [div_eq_div_iff (mul_pos two_pos hv).ne' (by norm_num)]
    ring
  unfold anisotropicGaussian
  rw [hq, he, ← hp]
  ring

/-- Change of variables `y = √v • w`: the Gaussian average at time `v` is the average of the
rescaled function against the density at time one. -/
theorem integral_anisotropicGaussian_mul_eq_scaled (A : Mat d) (F : Vec d → ℂ) (x : Vec d)
    {v : ℝ} (hv : 0 < v) :
    (∫ y, (anisotropicGaussian A v y : ℂ) * F (x - y)) =
      ∫ w, (anisotropicGaussian A 1 w : ℂ) * F (x - Real.sqrt v • w) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec d))
    (fun y => (anisotropicGaussian A v y : ℂ) * F (x - y)) (Real.sqrt v)
    (hR := Real.sqrt_nonneg v)
  rw [Module.finrank_fin_fun] at h
  have hs : Real.sqrt v ^ d ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr hv).ne'
  calc
    (∫ y, (anisotropicGaussian A v y : ℂ) * F (x - y)) =
        (Real.sqrt v ^ d) • ∫ w, (anisotropicGaussian A v (Real.sqrt v • w) : ℂ) *
          F (x - Real.sqrt v • w) := by
      rw [h, smul_smul, mul_inv_cancel₀ hs, one_smul]
    _ = ∫ w, (Real.sqrt v ^ d) • ((anisotropicGaussian A v (Real.sqrt v • w) : ℂ) *
          F (x - Real.sqrt v • w)) := (integral_smul _ _).symm
    _ = ∫ w, (anisotropicGaussian A 1 w : ℂ) * F (x - Real.sqrt v • w) := by
      congr 1
      funext w
      rw [← anisotropicGaussian_smul_sqrt A hv w, Complex.real_smul]
      push_cast
      ring

/-- The pointwise bound on the integrand: the density times a value of `F`. -/
theorem norm_anisotropicGaussian_mul_le (A : Mat d) {s : ℝ} (hs : 0 < s) (y : Vec d)
    {M : ℝ} (z : ℂ) (hz : ‖z‖ ≤ M) :
    ‖(anisotropicGaussian A s y : ℂ) * z‖ ≤ anisotropicGaussian A s y * M := by
  rw [norm_mul, Complex.norm_of_nonneg (anisotropicGaussian_nonneg A hs y)]
  exact mul_le_mul_of_nonneg_left hz (anisotropicGaussian_nonneg A hs y)

/-- Gaussian averages of a bounded continuous function are bounded by the same constant, and
they converge to the value at the center as the time decreases to zero. -/
theorem norm_integral_anisotropicGaussian_mul_le {d : ℕ} {A : Mat d} (hA : A.PosDef)
    {F : Vec d → ℂ} (hF : Continuous F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (x : Vec d) :
    (∀ v : ℝ, 0 < v → ‖∫ y, (anisotropicGaussian A v y : ℂ) * F (x - y)‖ ≤ M) ∧
      Tendsto (fun v : ℝ => ∫ y, (anisotropicGaussian A v y : ℂ) * F (x - y))
        (𝓝[>] 0) (𝓝 (F x)) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · calc
      ‖∫ y, (anisotropicGaussian A v y : ℂ) * F (x - y)‖ ≤
          ∫ y, anisotropicGaussian A v y * M :=
        norm_integral_le_of_norm_le ((integrable_anisotropicGaussian A hA v hv).mul_const M)
          (Eventually.of_forall fun y => norm_anisotropicGaussian_mul_le A hv y _ (hM _))
      _ = M := by rw [integral_mul_const, integral_anisotropicGaussian A hA v hv, one_mul]
  · have hlim : Tendsto (fun v : ℝ =>
        ∫ w, (anisotropicGaussian A 1 w : ℂ) * F (x - Real.sqrt v • w))
        (𝓝[>] 0) (𝓝 (∫ w, (anisotropicGaussian A 1 w : ℂ) * F x)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun w => anisotropicGaussian A 1 w * M) ?_ ?_
        ((integrable_anisotropicGaussian A hA 1 one_pos).mul_const M) ?_
      · refine Eventually.of_forall fun v => Continuous.aestronglyMeasurable ?_
        exact (Complex.continuous_ofReal.comp (contDiff_anisotropicGaussian A 1).continuous).mul
          (hF.comp (continuous_const.sub (continuous_id.const_smul (Real.sqrt v) :
            Continuous fun w : Vec d => Real.sqrt v • w)))
      · exact Eventually.of_forall fun v => Eventually.of_forall fun w =>
          norm_anisotropicGaussian_mul_le A one_pos w _ (hM _)
      · refine Eventually.of_forall fun w => ?_
        have hc : Continuous (fun v : ℝ =>
            (anisotropicGaussian A 1 w : ℂ) * F (x - Real.sqrt v • w)) :=
          continuous_const.mul
            (hF.comp (continuous_const.sub (Real.continuous_sqrt.smul continuous_const)))
        have h0 := hc.tendsto 0
        simp only [Real.sqrt_zero, zero_smul, sub_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
    rw [integral_mul_const, integral_complex_ofReal,
      integral_anisotropicGaussian A hA 1 one_pos, Complex.ofReal_one, one_mul] at hlim
    exact hlim.congr' (eventually_mem_nhdsWithin.mono fun v hv =>
      (integral_anisotropicGaussian_mul_eq_scaled A F x hv).symm)

end EinsteinFull
