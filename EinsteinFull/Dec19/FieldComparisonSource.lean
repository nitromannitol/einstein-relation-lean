import EinsteinFull.Dec19.Statements
import EinsteinFull.Dec19.SourceAverageBound
import EinsteinFull.Blueprint.G3.Proofs.W1SplitTailClosure

/-!
# The source operator of the Duhamel formula

At a positive time `v` the source operator sends a family of fields to half the sum of the
derivative averages of its members plus a multiple of the average of the member in the direction of
the force.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.Dec19

open EinsteinRelation EinsteinFull.Blueprint EinsteinFull.Blueprint.UnforcedIdentification

variable {d : ℕ} {Λ₀ r₀ : ℝ}

/-- The source operator at time `v`, force `w` and zeroth order coefficient `c`; it is zero for
`v ≤ 0`. -/
noncomputable def sourceOp (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ₀ r₀) (w c : ℂ) (v : ℝ) :
    (Fin d → Lp ℂ 2 (reducedLaw Q)) →L[ℂ] Lp ℂ 2 (reducedLaw Q) :=
  if hv : 0 < v then
    (1 / 2 : ℂ) • (∑ j : Fin d,
        (homogeneousDerivativeAverageCLM Q (firstDir hd) v hv w 1 (fun _ => j)).comp
          (ContinuousLinearMap.proj j)) +
      c • (homogeneousAverageCLM Q (firstDir hd) v hv w).comp
        (ContinuousLinearMap.proj (firstDir hd))
  else 0

theorem sourceOp_apply (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ₀ r₀) (w c : ℂ) (v : ℝ)
    (hv : 0 < v) (F : Fin d → Lp ℂ 2 (reducedLaw Q)) :
    sourceOp hd Q w c v F =
      (1 / 2 : ℂ) • ∑ j : Fin d,
          homogeneousDerivativeAverage Q (firstDir hd) v hv w 1 (fun _ => j) (F j) +
        c • homogeneousAverage Q (firstDir hd) v hv w (F (firstDir hd)) := by
  rw [sourceOp, dif_pos hv]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, homogeneousDerivativeAverageCLM_apply,
    homogeneousAverageCLM_apply]

/-- The square root of the sum of the squared norms of the Gaussian averages is at most
`sqrt d` times the norm of the family. -/
theorem sqrt_sum_gaussianAverage_le (hd : 2 ≤ d) (Q : EnvironmentLaw d Λ₀ r₀) (s : ℝ)
    (hs : 0 < s) (F : Fin d → Lp ℂ 2 (reducedLaw Q)) :
    Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q s hs (F j)‖ ^ 2) ≤
      Real.sqrt d * ‖F‖ := by
  have h : ∑ j : Fin d, ‖gaussianAverage hd Q s hs (F j)‖ ^ 2 ≤ (d : ℝ) * ‖F‖ ^ 2 := by
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        ‖gaussianAverage hd Q s hs (F j)‖ ^ 2 ≤ ‖F‖ ^ 2 := by
      intro j _
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((SplitTail.norm_gaussianAverage_le hd Q s hs (F j)).trans (norm_le_pi_norm F j)) 2
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg F)]

/-- The bounds of the source operator in terms of Gaussian averages of the family. -/
theorem exists_sourceOp_bounds (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r₀ : ℝ) (Q : EnvironmentLaw d Λ r₀) (w c : ℂ), ‖c‖ ≤ ‖w‖ →
      ∀ (F : Fin d → Lp ℂ 2 (reducedLaw Q)) (v : ℝ) (hv : 0 < v),
      (‖sourceOp hd Q w c v F‖ ≤ C * Real.exp (C * ‖w‖ ^ 2 * v) * v ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q (v / 4) (by linarith) (F j)‖ ^ 2)) ∧
      ∀ r : ℝ, 0 ≤ r →
        ‖sourceOp hd Q w c (v + r) F - sourceOp hd Q w c v F‖ ≤
          C * r * v ^ (-(3 / 2 : ℝ)) * Real.exp (C * ‖w‖ ^ 2 * (v + r)) *
            Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q (v / 8) (by linarith) (F j)‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_derivative_add_homogeneousAverage_le d hd Λ hΛ
  refine ⟨C, hC, fun r₀ Q w c hc F v hv => ?_⟩
  exact h r₀ Q w c hc F (fun u => sourceOp hd Q w c u F)
    (fun u hu => sourceOp_apply hd Q w c u hu F) v hv

/-- The source operator is continuous in the time, in the operator norm, at positive times. -/
theorem continuousOn_sourceOp (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (Q : EnvironmentLaw d Λ r₀)
    (w c : ℂ) (hc : ‖c‖ ≤ ‖w‖) :
    ContinuousOn (fun v : ℝ => sourceOp hd Q w c v) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := exists_sourceOp_bounds d hd Λ hΛ
  intro v₀ hv₀
  have hv₀' : 0 < v₀ := hv₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * (v₀ / 2) ^ (-(3 / 2 : ℝ)) *
      Real.exp (C * ‖w‖ ^ 2 * (2 * v₀)) * Real.sqrt d := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    have : (0 : ℝ) ≤ (v₀ / 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le this) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  have hstep : ∀ x y : ℝ, v₀ / 2 ≤ x → x ≤ y → y ≤ 2 * v₀ →
      ‖sourceOp hd Q w c y - sourceOp hd Q w c x‖ ≤ K * (y - x) := by
    intro x y hx hxy hy
    have hx0 : 0 < x := by linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 (sub_nonneg.mpr hxy)) ?_
    intro F
    have h2 := (h r₀ Q w c hc F x hx0).2 (y - x) (sub_nonneg.mpr hxy)
    rw [add_sub_cancel] at h2
    rw [sub_apply]
    refine h2.trans ?_
    have hp : x ^ (-(3 / 2 : ℝ)) ≤ (v₀ / 2) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hx (by norm_num)
    have he : Real.exp (C * ‖w‖ ^ 2 * y) ≤ Real.exp (C * ‖w‖ ^ 2 * (2 * v₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy (by positivity))
    have hN := sqrt_sum_gaussianAverage_le hd Q (x / 8) (by linarith) F
    have hxy0 : 0 ≤ y - x := sub_nonneg.mpr hxy
    have hp0 : (0 : ℝ) ≤ (v₀ / 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    calc C * (y - x) * x ^ (-(3 / 2 : ℝ)) * Real.exp (C * ‖w‖ ^ 2 * y) *
          Real.sqrt (∑ j : Fin d, ‖gaussianAverage hd Q (x / 8) (by linarith) (F j)‖ ^ 2)
        ≤ C * (y - x) * (v₀ / 2) ^ (-(3 / 2 : ℝ)) * Real.exp (C * ‖w‖ ^ 2 * (2 * v₀)) *
            (Real.sqrt d * ‖F‖) := by
          have hC0 := hC.le
          gcongr
      _ = K * (y - x) * ‖F‖ := by rw [hK]; ring
  refine continuousAt_of_locally_lipschitz (r := v₀ / 2) (by linarith) K fun y hy => ?_
  rw [Real.dist_eq] at hy
  rw [abs_lt] at hy
  rw [dist_eq_norm, Real.dist_eq]
  rcases le_total y v₀ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, norm_sub_rev]
    exact hstep y v₀ (by linarith) hle (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hstep v₀ y (by linarith) hle (by linarith)

end EinsteinFull.Dec19
