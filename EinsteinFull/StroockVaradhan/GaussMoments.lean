import EinsteinFull.StroockVaradhan.GaussianStein
import Mathlib.Algebra.Order.Chebyshev

/-!
# Moments of linear functionals of the standard Gaussian vector

Under the standard Gaussian law on `Vec d`, every linear functional `z ↦ a · z` has finite moments
of all orders; the law is invariant under `z ↦ -z`, so odd moments vanish; and the second and
fourth moments are bounded by `d Σ aᵢ²` and `d³ c₄ Σ aᵢ⁴`, where `c₄` is the fourth moment of the
standard real Gaussian law.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem memLp_coord_stdGauss (i : Fin d) (p : ℝ≥0) :
    MemLp (fun z : Vec d => z i) p (stdGauss d) := by
  have hmp : MeasurePreserving (fun z : Vec d => z i) (stdGauss d) (gaussianReal 0 1) := by
    unfold stdGauss
    exact measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  exact (memLp_id_gaussianReal p).comp_measurePreserving hmp

theorem memLp_dot_stdGauss (a : Vec d) (p : ℝ≥0) :
    MemLp (fun z : Vec d => dot a z) p (stdGauss d) := by
  unfold dot
  exact memLp_finsetSum _ fun i _ => (memLp_coord_stdGauss i p).const_mul (a i)

theorem integrable_dot_pow_stdGauss (a : Vec d) (n : ℕ) :
    Integrable (fun z : Vec d => dot a z ^ n) (stdGauss d) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have h := (memLp_dot_stdGauss a n).integrable_norm_pow hn.ne'
    refine h.mono' ((memLp_dot_stdGauss a 1).aestronglyMeasurable.pow n)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]

/-- The standard Gaussian law is invariant under `z ↦ -z`. -/
theorem map_neg_stdGauss : (stdGauss d).map (fun z => -z) = stdGauss d := by
  unfold stdGauss
  have h := Measure.pi_map_pi (μ := fun _ : Fin d => gaussianReal 0 1)
    (f := fun _ (x : ℝ) => -x) (fun _ => measurable_neg.aemeasurable)
  have e : (fun x : Vec d => fun i => -x i) = fun z => -z := rfl
  rw [e] at h
  rw [h]
  congr 1
  funext i
  rw [gaussianReal_map_neg, neg_zero]

/-- Odd functions have zero mean under the standard Gaussian law. -/
theorem integral_odd_stdGauss {g : Vec d → ℝ} (hg : ∀ z, g (-z) = -g z) :
    ∫ z, g z ∂stdGauss d = 0 := by
  have h : ∫ z, g z ∂stdGauss d = ∫ z, g (-z) ∂stdGauss d := by
    conv_lhs => rw [← map_neg_stdGauss]
    exact integral_map_equiv (MeasurableEquiv.neg (Vec d)) g
  have h2 : ∫ z, g (-z) ∂stdGauss d = -∫ z, g z ∂stdGauss d := by
    simp_rw [hg]
    exact integral_neg _
  linarith

theorem dot_neg_right (a z : Vec d) : dot a (-z) = -dot a z := by
  simp [dot, Finset.sum_neg_distrib]

theorem integral_dot_stdGauss (a : Vec d) : ∫ z, dot a z ∂stdGauss d = 0 :=
  integral_odd_stdGauss fun z => dot_neg_right a z

theorem integral_dot_pow_three_stdGauss (a : Vec d) : ∫ z, dot a z ^ 3 ∂stdGauss d = 0 :=
  integral_odd_stdGauss fun z => by rw [dot_neg_right]; ring

/-- The second moment bound `E (a · Z)² ≤ d Σ aᵢ²`. -/
theorem integral_dot_sq_le_stdGauss (a : Vec d) :
    ∫ z, dot a z ^ 2 ∂stdGauss d ≤ d * ∑ i, a i ^ 2 := by
  have hpt : ∀ z : Vec d, dot a z ^ 2 ≤ d * ∑ i, a i ^ 2 * z i ^ 2 := fun z => by
    have hcs : (∑ i, a i * z i) ^ 2 ≤ (d : ℝ) * ∑ i, (a i * z i) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => a i * z i)
      simpa using this
    unfold dot
    refine hcs.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint2 : ∀ i, Integrable (fun z : Vec d => z i ^ 2) (stdGauss d) := fun i => by
    have h := (memLp_coord_stdGauss i 2).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [Real.norm_eq_abs, sq_abs]
  have hz2 : ∀ i : Fin d, ∫ z, z i ^ 2 ∂stdGauss d = 1 := fun i => by
    have hmp : MeasurePreserving (fun z : Vec d => z i) (stdGauss d) (gaussianReal 0 1) := by
      unfold stdGauss
      exact measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
    have e : ∫ z, z i ^ 2 ∂stdGauss d = ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
      rw [← hmp.map_eq, integral_map (f := fun x : ℝ => x ^ 2)
        (show Measurable fun z : Vec d => z i from measurable_pi_apply i).aemeasurable
        (continuous_pow 2).aestronglyMeasurable]
    rw [e]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (measurable_id'.aemeasurable)] at hv
    simpa [integral_id_gaussianReal] using hv
  calc ∫ z, dot a z ^ 2 ∂stdGauss d ≤ ∫ z, d * ∑ i, a i ^ 2 * z i ^ 2 ∂stdGauss d :=
        integral_mono (integrable_dot_pow_stdGauss a 2)
          ((integrable_finsetSum _ fun i _ => (hint2 i).const_mul _).const_mul _) hpt
    _ = d * ∑ i, a i ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => (hint2 i).const_mul _]
        simp_rw [integral_const_mul, hz2, mul_one]

/-- The fourth moment of the standard real Gaussian law. -/
noncomputable def gaussFourth : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

theorem integral_coord_pow_stdGauss (i : Fin d) (n : ℕ) :
    ∫ z, z i ^ n ∂stdGauss d = ∫ x, x ^ n ∂gaussianReal 0 1 := by
  have hmp : MeasurePreserving (fun z : Vec d => z i) (stdGauss d) (gaussianReal 0 1) := by
    unfold stdGauss
    exact measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  rw [← hmp.map_eq, integral_map (f := fun x : ℝ => x ^ n)
    (show Measurable fun z : Vec d => z i from measurable_pi_apply i).aemeasurable
    (continuous_pow n).aestronglyMeasurable]

/-- The fourth moment bound `E (a · Z)⁴ ≤ d³ c₄ Σ aᵢ⁴`. -/
theorem integral_dot_pow_four_le_stdGauss (a : Vec d) :
    ∫ z, dot a z ^ 4 ∂stdGauss d ≤ d ^ 3 * gaussFourth * ∑ i, a i ^ 4 := by
  have hpt : ∀ z : Vec d, dot a z ^ 4 ≤ (d : ℝ) ^ 3 * ∑ i, a i ^ 4 * z i ^ 4 := fun z => by
    have h1 : (∑ i, a i * z i) ^ 2 ≤ (d : ℝ) * ∑ i, (a i * z i) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => a i * z i)
    have h2 : (∑ i, (a i * z i) ^ 2) ^ 2 ≤ (d : ℝ) * ∑ i, ((a i * z i) ^ 2) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (a i * z i) ^ 2)
    have h0 : 0 ≤ (∑ i, a i * z i) ^ 2 := sq_nonneg _
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    unfold dot
    calc (∑ i, a i * z i) ^ 4 = ((∑ i, a i * z i) ^ 2) ^ 2 := by ring
      _ ≤ ((d : ℝ) * ∑ i, (a i * z i) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (d : ℝ) ^ 2 * (∑ i, (a i * z i) ^ 2) ^ 2 := by ring
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) * ∑ i, ((a i * z i) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (d : ℝ) ^ 3 * ∑ i, a i ^ 4 * z i ^ 4 := by
          rw [← mul_assoc, ← pow_succ]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
  have hint4 : ∀ i, Integrable (fun z : Vec d => z i ^ 4) (stdGauss d) := fun i => by
    have h := (memLp_coord_stdGauss i 4).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    refine h.mono' ((memLp_coord_stdGauss i 1).aestronglyMeasurable.pow 4)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc ∫ z, dot a z ^ 4 ∂stdGauss d ≤ ∫ z, (d : ℝ) ^ 3 * ∑ i, a i ^ 4 * z i ^ 4 ∂stdGauss d :=
        integral_mono (integrable_dot_pow_stdGauss a 4)
          ((integrable_finsetSum _ fun i _ => (hint4 i).const_mul _).const_mul _) hpt
    _ = d ^ 3 * gaussFourth * ∑ i, a i ^ 4 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => (hint4 i).const_mul _]
        simp_rw [integral_const_mul, integral_coord_pow_stdGauss, gaussFourth]
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

end EinsteinFull.StroockVaradhan
