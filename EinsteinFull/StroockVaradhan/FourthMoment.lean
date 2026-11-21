import EinsteinFull.StroockVaradhan.BrownianIndependence
import EinsteinFull.StroockVaradhan.GaussMoments
import EinsteinFull.StroockVaradhan.LocalCoefficients

/-!
# Fourth moments of Gaussian steps

For a real past variable `m` and a bounded past vector `a`, the step `m + a · (γ_u - γ_s)` of a
Brownian law satisfies `E (m + a · Δ)⁴ ≤ E m⁴ + 6 r d² A² E m² + r² d⁴ c₄ A⁴` and
`E (m + a · Δ)² ≤ E m² + r d² A²` with `r = u - s` and `|aₗ| ≤ A`: conditionally on the past the
step is Gaussian, its odd moments vanish, and its even moments are bounded by `GaussMoments`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem dot_smul_right_vec (a z : Vec d) (c : ℝ) : dot a (c • z) = c * dot a z := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The fourth moment of a Gaussian step from a fixed point. -/
theorem integral_step_pow_four (m : ℝ) (a : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z, (m + dot a (Real.sqrt r • z)) ^ 4 ∂stdGauss d =
      m ^ 4 + 6 * m ^ 2 * r * ∫ z, dot a z ^ 2 ∂stdGauss d +
        r ^ 2 * ∫ z, dot a z ^ 4 ∂stdGauss d := by
  set q := Real.sqrt r with hq
  have hs2 : q ^ 2 = r := by rw [hq, Real.sq_sqrt hr]
  have hw : ∀ z : Vec d, (m + dot a (q • z)) ^ 4 = m ^ 4 + (4 * m ^ 3 * q) * dot a z +
      (6 * m ^ 2 * r) * dot a z ^ 2 + (4 * m * r * q) * dot a z ^ 3 + r ^ 2 * dot a z ^ 4 := by
    intro z
    rw [dot_smul_right_vec]
    linear_combination (6 * m ^ 2 * dot a z ^ 2 + 4 * m * dot a z ^ 3 * q +
      dot a z ^ 4 * (q ^ 2 + r)) * hs2
  simp_rw [hw]
  have i0 : Integrable (fun _ : Vec d => m ^ 4) (stdGauss d) := integrable_const _
  have i1 := (integrable_dot_pow_stdGauss a 1).const_mul (4 * m ^ 3 * q)
  have i2 := (integrable_dot_pow_stdGauss a 2).const_mul (6 * m ^ 2 * r)
  have i3 := (integrable_dot_pow_stdGauss a 3).const_mul (4 * m * r * q)
  have i4 := (integrable_dot_pow_stdGauss a 4).const_mul (r ^ 2)
  simp only [pow_one] at i1
  have j1 : Integrable (fun z : Vec d => m ^ 4 + 4 * m ^ 3 * q * dot a z) (stdGauss d) :=
    i0.add i1
  have j2 : Integrable (fun z : Vec d => m ^ 4 + 4 * m ^ 3 * q * dot a z +
      6 * m ^ 2 * r * dot a z ^ 2) (stdGauss d) := j1.add i2
  have j3 : Integrable (fun z : Vec d => m ^ 4 + 4 * m ^ 3 * q * dot a z +
      6 * m ^ 2 * r * dot a z ^ 2 + 4 * m * r * q * dot a z ^ 3) (stdGauss d) := j2.add i3
  rw [integral_add j3 i4, integral_add j2 i3, integral_add j1 i2, integral_add i0 i1,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_dot_stdGauss, integral_dot_pow_three_stdGauss, probReal_univ,
    one_smul]
  ring

/-- The second moment of a Gaussian step from a fixed point. -/
theorem integral_step_sq (m : ℝ) (a : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z, (m + dot a (Real.sqrt r • z)) ^ 2 ∂stdGauss d =
      m ^ 2 + r * ∫ z, dot a z ^ 2 ∂stdGauss d := by
  set q := Real.sqrt r with hq
  have hs2 : q ^ 2 = r := by rw [hq, Real.sq_sqrt hr]
  have hw : ∀ z : Vec d, (m + dot a (q • z)) ^ 2 =
      m ^ 2 + (2 * m * q) * dot a z + r * dot a z ^ 2 := by
    intro z
    rw [dot_smul_right_vec]
    linear_combination dot a z ^ 2 * hs2
  simp_rw [hw]
  have i0 : Integrable (fun _ : Vec d => m ^ 2) (stdGauss d) := integrable_const _
  have i1 := (integrable_dot_pow_stdGauss a 1).const_mul (2 * m * q)
  have i2 := (integrable_dot_pow_stdGauss a 2).const_mul r
  simp only [pow_one] at i1
  have j1 : Integrable (fun z : Vec d => m ^ 2 + 2 * m * q * dot a z) (stdGauss d) := i0.add i1
  rw [integral_add j1 i2, integral_add i0 i1, integral_const, integral_const_mul,
    integral_const_mul, integral_dot_stdGauss, probReal_univ, one_smul]
  ring

end EinsteinFull.StroockVaradhan
