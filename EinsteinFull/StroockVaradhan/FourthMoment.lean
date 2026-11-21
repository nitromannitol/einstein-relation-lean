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

theorem measurable_dot_uncurry : Measurable fun p : Vec d × Vec d => dot p.1 p.2 := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)

theorem abs_clampCube_zero_le {A : ℝ} (hA : 0 ≤ A) (a : Vec d) (l : Fin d) :
    |clampCube 0 A a l| ≤ A := by
  have h := clampCube_mem_closedBall (0 : Vec d) hA a
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact ((norm_le_pi_norm (clampCube 0 A a) l).trans h).trans' (by rw [Real.norm_eq_abs])

theorem clampCube_zero_of_abs_le {A : ℝ} {a : Vec d} (ha : ∀ l, |a l| ≤ A) (hA : 0 ≤ A) :
    clampCube 0 A a = a := by
  refine clampCube_of_mem ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hA).mpr fun l => by rw [Real.norm_eq_abs]; exact ha l

theorem abs_dot_le_sum (a z : Vec d) {A : ℝ} (ha : ∀ l, |a l| ≤ A) :
    |dot a z| ≤ ∑ l, A * |z l| := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ha l) (abs_nonneg _)

theorem sum_pow_four_le (A : ℝ) (z : Vec d) :
    (∑ l, A * |z l|) ^ 4 ≤ (d : ℝ) ^ 3 * ∑ l, A ^ 4 * z l ^ 4 := by
  have h1 : (∑ l, A * |z l|) ^ 2 ≤ (d : ℝ) * ∑ l, (A * |z l|) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => A * |z l|)
  have h2 : (∑ l, (A * |z l|) ^ 2) ^ 2 ≤ (d : ℝ) * ∑ l, ((A * |z l|) ^ 2) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => (A * |z l|) ^ 2)
  have h0 : 0 ≤ (∑ l, A * |z l|) ^ 2 := sq_nonneg _
  calc (∑ l, A * |z l|) ^ 4 = ((∑ l, A * |z l|) ^ 2) ^ 2 := by ring
    _ ≤ ((d : ℝ) * ∑ l, (A * |z l|) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (d : ℝ) ^ 2 * (∑ l, (A * |z l|) ^ 2) ^ 2 := by ring
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) * ∑ l, ((A * |z l|) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (d : ℝ) ^ 3 * ∑ l, A ^ 4 * z l ^ 4 := by
        rw [← mul_assoc, ← pow_succ]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_pow, mul_pow, sq_abs]
        ring

theorem sum_sq_le_of_abs_le {a : Vec d} {A : ℝ} (ha : ∀ l, |a l| ≤ A) :
    ∑ l, a l ^ 2 ≤ d * A ^ 2 := by
  calc ∑ l, a l ^ 2 ≤ ∑ _l : Fin d, A ^ 2 := Finset.sum_le_sum fun l _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha l) 2
    _ = d * A ^ 2 := by simp

theorem sum_pow_four_le_of_abs_le {a : Vec d} {A : ℝ} (ha : ∀ l, |a l| ≤ A) :
    ∑ l, a l ^ 4 ≤ d * A ^ 4 := by
  calc ∑ l, a l ^ 4 ≤ ∑ _l : Fin d, A ^ 4 := Finset.sum_le_sum fun l _ => by
        have h : a l ^ 4 = |a l| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        rw [h]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha l) 4
    _ = d * A ^ 4 := by simp

end EinsteinFull.StroockVaradhan
