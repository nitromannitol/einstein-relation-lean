import EinsteinFull.StroockVaradhan.BallScaling
import PDEFoundation.PDE.LocalLaplacianEstimate

/-!
# A global Calderón–Zygmund bound for smooth functions

For a smooth `w` with square-integrable second derivatives and `Δ w ∈ Lᵖ`, `p ≥ 4`,
`‖∂ᵢ∂ₖ w‖_p ≤ K p ‖Δ w‖_p`. The local Laplacian estimate on the unit ball
(`PDE.exists_localLaplacianLp_constants`) is applied to `y ↦ ∂ₖ w(R y)`, which solves
`-Δ u = div F` with `F = -R (Δ w)(R ·) eₖ`; rescaling gives
`‖∇∂ₖ w‖_{L^p(B_{R/2})} ≤ C R^{d/p - d/2} ‖∇∂ₖ w‖_{L²} + K p ‖Δ w‖_p`, and `R → ∞`.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem vecEuclideanNorm_smul (R : ℝ) (v : Vec d) :
    PDE.vecEuclideanNorm (R • v) = |R| * PDE.vecEuclideanNorm v := by
  unfold PDE.vecEuclideanNorm
  rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq_eq_abs]

theorem abs_apply_le_vecEuclideanNorm (v : Vec d) (i : Fin d) :
    |v i| ≤ PDE.vecEuclideanNorm v := by
  unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- The rescaled gradient is the rescaled gradient of `∂ₖ w`. -/
theorem classicalGradient_scaledD1 {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (R : ℝ)
    (k : Fin d) (y : Vec d) :
    PDE.classicalGradient (scaledD1 w R k) y = R • PDE.classicalGradient (D1 w k) (R • y) := by
  funext i
  change D1 (scaledD1 w R k) i y = R * D1 (D1 w k) i (R • y)
  rw [D1_scaledD1 hw R i k y]
  rfl

theorem vecEuclideanNorm_scaledForcing (w : Vec d → ℝ) (R : ℝ) (k : Fin d) (y : Vec d) :
    PDE.vecEuclideanNorm (scaledForcing w R k y) = |R| * |lap w (R • y)| := by
  have h : scaledForcing w R k y = (-(R * lap w (R • y))) • PDE.basisVec k := by
    funext i
    by_cases hik : i = k
    · subst hik
      simp [scaledForcing, PDE.basisVec]
    · simp [scaledForcing, PDE.basisVec, hik, Pi.single_apply]
  rw [h, vecEuclideanNorm_smul, abs_neg, abs_mul]
  have hb : PDE.vecEuclideanNorm (PDE.basisVec k : Vec d) = 1 := by
    unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
    rw [Finset.sum_eq_single k]
    · simp [PDE.basisVec]
    · intro j _ hj
      simp [PDE.basisVec, hj]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hb, mul_one]

end EinsteinFull.StroockVaradhan
