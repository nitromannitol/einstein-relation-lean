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
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_const_mul (hdl l)]
  have h2 := D1_comp_mulVec (hD1 l) T i y
  change T l j * fderiv ℝ (fun z => D1 f l (T.mulVec z)) y (unitVector i) = _
  rw [show fderiv ℝ (fun z => D1 f l (T.mulVec z)) y (unitVector i) =
    D1 (fun z => D1 f l (T.mulVec z)) i y from rfl, h2, Finset.mul_sum]
  rfl

theorem sum_reverse4 (F : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, ∑ l, ∑ m, F i j l m = ∑ m, ∑ l, ∑ j, ∑ i, F i j l m := by
  calc ∑ i, ∑ j, ∑ l, ∑ m, F i j l m = ∑ i, ∑ j, ∑ m, ∑ l, F i j l m :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ m, ∑ j, ∑ l, F i j l m := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ j, ∑ l, F i j l m := Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ l, ∑ j, F i j l m :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ m, ∑ l, ∑ i, ∑ j, F i j l m := Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ m, ∑ l, ∑ j, ∑ i, F i j l m :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm

/-- The generator under a linear change of variables. -/
theorem svGenerator_comp_mulVec (A : Vec d → Mat d) (b : Vec d → Vec d) {T S : Mat d}
    (hST : S * T = 1) {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (y : Vec d) :
    External.Draft.svGenerator A b (fun z => f (T.mulVec z)) y =
      External.Draft.svGenerator (fun z => T * A (S.mulVec z) * T.transpose)
        (fun z => T.mulVec (b (S.mulVec z))) f (T.mulVec y) := by
  have hSy : S.mulVec (T.mulVec y) = y := by rw [Matrix.mulVec_mulVec, hST, Matrix.one_mulVec]
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  change (1 / 2 : ℝ) * ∑ i, ∑ j, A y i j * D2 (fun z => f (T.mulVec z)) i j y +
      ∑ i, b y i * D1 (fun z => f (T.mulVec z)) i y =
    (1 / 2 : ℝ) * ∑ i, ∑ j, (T * A (S.mulVec (T.mulVec y)) * T.transpose) i j *
      D2 f i j (T.mulVec y) + ∑ i, T.mulVec (b (S.mulVec (T.mulVec y))) i * D1 f i (T.mulVec y)
  rw [hSy]
  simp_rw [D2_comp_mulVec hf T, D1_comp_mulVec hd T]
  congr 1
  · congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [sum_reverse4 (fun i j l m => A y i j * (T l j * (T m i * D2 f m l (T.mulVec y))))]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring

end EinsteinFull.StroockVaradhan
