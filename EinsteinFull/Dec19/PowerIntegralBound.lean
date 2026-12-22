import EinsteinFull.Frozen.ClockGaussianProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An elementary bound for the integral of a power of `1 + r`

For an exponent `-a` larger than `-1`, the function `r ↦ (1 + r) ^ (-a)` is integrable on
`[0, T]`, and its integral is at most the value of the primitive `(1 + r) ^ (1 - a) / (1 - a)`
at the upper endpoint `T`.
-/

open MeasureTheory Set

namespace EinsteinFull

/-- On `[0, T]` the function `r ↦ (1 + r) ^ (-a)` is continuous, since `1 + r` is positive
there; hence it is interval integrable. -/
lemma intervalIntegrable_one_add_rpow_neg {a T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun r : ℝ => (1 + r) ^ (-a)) volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
  intro x hx
  rw [uIcc_of_le hT] at hx
  left
  have : 0 ≤ x := hx.1
  show (1 : ℝ) + x ≠ 0
  exact ne_of_gt (by linarith)

/-- After the substitution `u = 1 + r`, the integral of `(1 + r) ^ (-a)` over `[0, T]` equals
`((1 + T) ^ (1 - a) - 1) / (1 - a)` whenever `a < 1`. -/
lemma intervalIntegral_one_add_rpow_neg_eq {a T : ℝ} (ha : a < 1) :
    ∫ r in (0 : ℝ)..T, (1 + r) ^ (-a) = ((1 + T) ^ (1 - a) - 1) / (1 - a) := by
  have h := intervalIntegral.integral_comp_add_left (fun u : ℝ => u ^ (-a)) (a := 0) (b := T) 1
  rw [add_zero] at h
  rw [h, integral_rpow (Or.inl (by linarith)), neg_add_eq_sub, Real.one_rpow]

/-- The integral of a power larger than `-1` of `1 + r` from `0` to `T` is bounded by the
value of its primitive at `T`. -/
theorem intervalIntegral_one_add_rpow_neg_le {a T : ℝ} (ha : a < 1) (hT : 0 ≤ T) :
    IntervalIntegrable (fun r : ℝ => (1 + r) ^ (-a)) volume 0 T ∧
      ∫ r in (0 : ℝ)..T, (1 + r) ^ (-a) ≤ (1 + T) ^ (1 - a) / (1 - a) := by
  refine ⟨intervalIntegrable_one_add_rpow_neg hT, ?_⟩
  rw [intervalIntegral_one_add_rpow_neg_eq ha]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)

end EinsteinFull
