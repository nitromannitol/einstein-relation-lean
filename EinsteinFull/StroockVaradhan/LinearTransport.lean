import EinsteinFull.StroockVaradhan.MarginalUniqueness
import EinsteinFull.StroockVaradhan.HeatSemigroup

/-!
# Linear changes of variables in the martingale problem

For an invertible matrix `T` with inverse `S`, the image of a solution of the martingale problem
for `(A, b)` under `γ ↦ T γ` solves the martingale problem for `A' = T A(S ·) Tᵀ`,
`b' = T b(S ·)`, with the image initial law: `L_{A,b} (f ∘ T) = (L_{A',b'} f) ∘ T`.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The linear map of a matrix as a continuous linear map. -/
noncomputable def matCLM (T : Mat d) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin T)

theorem matCLM_apply (T : Mat d) (y : Vec d) : matCLM T y = T.mulVec y := rfl

theorem mulVec_unitVector (T : Mat d) (j : Fin d) (l : Fin d) :
    T.mulVec (unitVector j) l = T l j := by
  simp [unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- First derivatives of `f ∘ T`. -/
theorem D1_comp_mulVec {f : Vec d → ℝ} (hf : Differentiable ℝ f) (T : Mat d) (j : Fin d)
    (y : Vec d) :
    D1 (fun z => f (T.mulVec z)) j y = ∑ l, T l j * D1 f l (T.mulVec y) := by
  have h : HasFDerivAt (fun z => f (T.mulVec z)) ((fderiv ℝ f (T.mulVec y)).comp (matCLM T)) y :=
    (hf (T.mulVec y)).hasFDerivAt.comp y (matCLM T).hasFDerivAt
  show fderiv ℝ (fun z => f (T.mulVec z)) y (unitVector j) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, matCLM_apply, fderiv_apply_eq_sum]
  simp only [mulVec_unitVector]

/-- Second derivatives of `f ∘ T`. -/
theorem D2_comp_mulVec {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (T : Mat d) (i j : Fin d)
    (y : Vec d) :
    D2 (fun z => f (T.mulVec z)) i j y =
      ∑ l, ∑ m, T l j * (T m i * D2 f m l (T.mulVec y)) := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hD1 : ∀ l, Differentiable ℝ (D1 f l) := fun l =>
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hfun : D1 (fun z => f (T.mulVec z)) j = fun z => ∑ l, T l j * D1 f l (T.mulVec z) :=
    funext fun z => D1_comp_mulVec hd T j z
  change D1 (D1 (fun z => f (T.mulVec z)) j) i y = _
  rw [hfun]
  have hdl : ∀ l, DifferentiableAt ℝ (fun z => D1 f l (T.mulVec z)) y := fun l =>
    ((hD1 l) (T.mulVec y)).comp y (matCLM T).differentiableAt
  show fderiv ℝ (fun z => ∑ l, T l j * D1 f l (T.mulVec z)) y (unitVector i) = _
  rw [fderiv_fun_sum (fun l _ => (hdl l).const_mul (T l j))]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_const_mul (hdl l)]
  have h2 := D1_comp_mulVec (hD1 l) T i y
  change T l j * fderiv ℝ (fun z => D1 f l (T.mulVec z)) y (unitVector i) = _
  rw [show fderiv ℝ (fun z => D1 f l (T.mulVec z)) y (unitVector i) =
    D1 (fun z => D1 f l (T.mulVec z)) i y from rfl, h2, Finset.mul_sum]
  rfl

end EinsteinFull.StroockVaradhan
