import EinsteinFull.StroockVaradhan.MPFunctional

/-!
# The error of freezing the coefficients

For uniformly continuous coefficients `a = σ σᵀ` and `β`, the generator frozen at `ξ` differs from
the generator at `y` by at most `ε` once `ξ` is `δ`-close to `y`. Along an Euler path the frozen
position `ξ` is the position at the last grid time, which by the fourth moment bound is `δ`-close
to the current position outside an event of probability `O(h² / δ⁴)`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Uniformity

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ} {σ : Vec d → Mat d} {β : Vec d → Vec d}

/-- The frozen generator is uniformly close to the true generator for nearby freezing points. -/
theorem exists_frozenGen_close (hσu : ∀ i j, UniformContinuous fun y => (σ y * (σ y).transpose) i j)
    (hβu : ∀ i, UniformContinuous fun y => β y i) {f : Vec d → ℝ} {m : ℝ} (hf : BoundedC2 m f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ξ y : Vec d, dist ξ y < δ → |frozenGen σ β ξ f y - frozenGen σ β y f y| ≤ ε := by
  have hm := hf.nonneg
  set c : ℝ := (1 / 2) * (d * (d * m)) + d * m + 1 with hc
  have hc0 : 0 < c := by positivity
  set ε' : ℝ := ε / c with hε'
  have hε'0 : 0 < ε' := div_pos hε hc0
  have hA : ∀ᶠ p in 𝓤 (Vec d), ∀ i j, |(σ p.1 * (σ p.1).transpose) i j -
      (σ p.2 * (σ p.2).transpose) i j| < ε' := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have h := Metric.uniformContinuous_iff.mp (hσu i j) ε' hε'0
    obtain ⟨δ, hδ, hδ'⟩ := h
    filter_upwards [Metric.dist_mem_uniformity hδ] with p hp
    have := hδ' hp
    rwa [Real.dist_eq] at this
  have hB : ∀ᶠ p in 𝓤 (Vec d), ∀ i, |β p.1 i - β p.2 i| < ε' := by
    refine Filter.eventually_all.mpr fun i => ?_
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp (hβu i) ε' hε'0
    filter_upwards [Metric.dist_mem_uniformity hδ] with p hp
    have := hδ' hp
    rwa [Real.dist_eq] at this
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.mp (hA.and hB)
  refine ⟨δ, hδ, fun ξ y hξy => ?_⟩
  obtain ⟨hAξ, hBξ⟩ := hδU hξy
  unfold frozenGen
  rw [svGenerator_const_apply, svGenerator_const_apply]
  have e : ∀ (S : Mat d) (i j : Fin d), ∑ l, S i l * S j l = (S * S.transpose) i j := by
    intro S i j
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [e]
  have h1 : |(1 / 2 : ℝ) * ∑ i, ∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y -
      (1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j * D2 f i j y| ≤
      (1 / 2) * (d * (d * (ε' * m))) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y -
          ∑ j, (σ y * (σ y).transpose) i j * D2 f i j y|
        ≤ ∑ _i : Fin d, (d * (ε' * m)) := Finset.sum_le_sum fun i _ => by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j, |(σ ξ * (σ ξ).transpose) i j * D2 f i j y -
                (σ y * (σ y).transpose) i j * D2 f i j y|
              ≤ ∑ _j : Fin d, ε' * m := Finset.sum_le_sum fun j _ => by
                rw [← sub_mul, abs_mul]
                exact mul_le_mul (hAξ i j).le (hf.abs_D2_le i j y) (abs_nonneg _) hε'0.le
            _ = d * (ε' * m) := by simp
      _ = d * (d * (ε' * m)) := by simp
  have h2 : |∑ i, β ξ i * D1 f i y - ∑ i, β y i * D1 f i y| ≤ d * (ε' * m) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |β ξ i * D1 f i y - β y i * D1 f i y| ≤ ∑ _i : Fin d, ε' * m :=
          Finset.sum_le_sum fun i _ => by
            rw [← sub_mul, abs_mul]
            exact mul_le_mul (hBξ i).le (hf.abs_D1_le i y) (abs_nonneg _) hε'0.le
      _ = d * (ε' * m) := by simp
  have h3 : (1 / 2) * (d * (d * (ε' * m))) + d * (ε' * m) ≤ ε := by
    have : ε' * c = ε := by rw [hε']; field_simp
    nlinarith [mul_nonneg hε'0.le hm]
  calc |(1 / 2 : ℝ) * ∑ i, ∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y +
        ∑ i, β ξ i * D1 f i y - ((1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j *
          D2 f i j y + ∑ i, β y i * D1 f i y)|
      ≤ |(1 / 2 : ℝ) * ∑ i, ∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y -
          (1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j * D2 f i j y| +
        |∑ i, β ξ i * D1 f i y - ∑ i, β y i * D1 f i y| := by
        rw [show (1 / 2 : ℝ) * ∑ i, ∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y +
          ∑ i, β ξ i * D1 f i y - ((1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j *
            D2 f i j y + ∑ i, β y i * D1 f i y) =
          ((1 / 2 : ℝ) * ∑ i, ∑ j, (σ ξ * (σ ξ).transpose) i j * D2 f i j y -
            (1 / 2 : ℝ) * ∑ i, ∑ j, (σ y * (σ y).transpose) i j * D2 f i j y) +
          (∑ i, β ξ i * D1 f i y - ∑ i, β y i * D1 f i y) by ring]
        exact abs_add_le _ _
    _ ≤ (1 / 2) * (d * (d * (ε' * m))) + d * (ε' * m) := add_le_add h1 h2
    _ ≤ ε := h3

end EinsteinFull.StroockVaradhan
