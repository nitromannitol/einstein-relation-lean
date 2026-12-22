import EinsteinFull.Frozen.ClockGaussianProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An integral with an integrable singularity at an endpoint

For `0 ≤ γ < 1`, `0 ≤ β` and `t > 0`, the function `r ↦ (t/2 - r) ^ (-γ) * r ^ (-β)` is
integrable on `[t/4, t/2]`, and its integral is bounded by the size predicted by scaling,
namely `4 ^ (γ + β - 1) / (1 - γ) * t ^ (1 - γ - β)`.
-/

open MeasureTheory Set

namespace EinsteinFull

/-- For `-γ > -1`, the singular factor `r ↦ (t/2 - r) ^ (-γ)` is interval integrable on
`[t/4, t/2]`, being a reflected and shifted copy of the integrable power `u ^ (-γ)`. -/
lemma intervalIntegrable_half_sub_rpow {γ t : ℝ} (hγ : γ < 1) :
    IntervalIntegrable (fun r : ℝ => (t / 2 - r) ^ (-γ)) volume (t / 4) (t / 2) := by
  have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := t / 4) (b := 0)
    (by linarith : (-1 : ℝ) < -γ)).comp_sub_left (t / 2)
  have e1 : t / 2 - t / 4 = t / 4 := by ring
  rwa [e1, sub_zero] at h0

/-- The substitution `u = t/2 - r` turns the integral of the singular factor over
`[t/4, t/2]` into the integral of `u ^ (-γ)` over `[0, t/4]`, which equals
`(t/4) ^ (1 - γ) / (1 - γ)`. -/
lemma intervalIntegral_half_sub_rpow_eq {γ t : ℝ} (hγ : γ < 1) :
    ∫ r in (t / 4)..(t / 2), (t / 2 - r) ^ (-γ) = (t / 4) ^ (1 - γ) / (1 - γ) := by
  have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-γ))
    (a := t / 4) (b := t / 2) (t / 2)
  rw [h, sub_self, show t / 2 - t / 4 = t / 4 by ring,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -γ)),
    Real.zero_rpow (by linarith : (0 : ℝ) < -γ + 1).ne', sub_zero, neg_add_eq_sub]

/-- An integral with an integrable singularity at the endpoint `t/2` and a second factor
that is bounded on `[t/4, t/2]` has the size given by scaling. -/
theorem intervalIntegral_sub_rpow_mul_rpow_le {γ β t : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1)
    (hβ : 0 ≤ β) (ht : 0 < t) :
    IntervalIntegrable (fun r : ℝ => (t / 2 - r) ^ (-γ) * r ^ (-β)) volume (t / 4) (t / 2) ∧
      ∫ r in (t / 4)..(t / 2), (t / 2 - r) ^ (-γ) * r ^ (-β) ≤
        4 ^ (γ + β - 1) / (1 - γ) * t ^ (1 - γ - β) := by
  have ht4 : 0 < t / 4 := by positivity
  have hle : t / 4 ≤ t / 2 := by linarith
  have hI := intervalIntegrable_half_sub_rpow (t := t) hγ
  -- The second factor is continuous on `[t/4, t/2]`, where `r` stays positive.
  have hcont : ContinuousOn (fun r : ℝ => r ^ (-β)) (uIcc (t / 4) (t / 2)) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx
    rw [uIcc_of_le hle] at hx
    exact Or.inl (ne_of_gt (lt_of_lt_of_le ht4 hx.1))
  have hprod := hI.mul_continuousOn hcont
  refine ⟨hprod, ?_⟩
  calc ∫ r in (t / 4)..(t / 2), (t / 2 - r) ^ (-γ) * r ^ (-β)
      ≤ ∫ r in (t / 4)..(t / 2), (t / 2 - r) ^ (-γ) * (t / 4) ^ (-β) := by
        -- Since `r ≥ t/4` and `-β ≤ 0`, we have `r ^ (-β) ≤ (t/4) ^ (-β)`.
        apply intervalIntegral.integral_mono_on hle hprod (hI.mul_const _)
        intro r hr
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sub_nonneg.2 hr.2) _)
        exact Real.rpow_le_rpow_of_nonpos ht4 hr.1 (by linarith)
    _ = (t / 4) ^ (1 - γ) / (1 - γ) * (t / 4) ^ (-β) := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral_half_sub_rpow_eq hγ]
    _ = 4 ^ (γ + β - 1) / (1 - γ) * t ^ (1 - γ - β) := by
        -- Collect the powers: `(t/4) ^ (1 - γ - β) = 4 ^ (γ + β - 1) * t ^ (1 - γ - β)`.
        rw [div_mul_eq_mul_div, ← Real.rpow_add ht4, show 1 - γ + -β = 1 - γ - β by ring,
          Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 4),
          show γ + β - 1 = -(1 - γ - β) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
        ring

end EinsteinFull
