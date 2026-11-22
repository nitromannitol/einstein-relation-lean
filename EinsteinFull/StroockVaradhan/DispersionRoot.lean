import EinsteinFull.StroockVaradhan.CloseToConstant
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# The square root of a continuous diffusion matrix

For a continuous diffusion matrix `A` whose values are symmetric positive semidefinite, the
pointwise square root `σ = √A` is continuous and measurable, satisfies `σ σᵀ = A`, and its entries
are bounded by the square roots of the diagonal entries of `A`. Continuity is that of the
square root on positive semidefinite matrices, for the operator norm.
-/

open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- The pointwise square root of a diffusion matrix. -/
noncomputable def sqrtCoef (A : Vec d → Mat d) (y : Vec d) : Mat d :=
  CFC.sqrt (A y)

/-- A symmetric matrix with nonnegative quadratic form is nonnegative in the matrix order. -/
theorem nonneg_of_quadratic {M : Mat d} (hsym : M.transpose = M)
    (hpos : ∀ ξ : Vec d, 0 ≤ dot ξ (M.mulVec ξ)) : 0 ≤ M := by
  refine Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩)
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsym
  · intro ξ
    simpa only [star_trivial, dot, dotProduct] using hpos ξ

theorem transpose_sqrtCoef (A : Vec d → Mat d) (y : Vec d) :
    (sqrtCoef A y).transpose = sqrtCoef A y := by
  unfold sqrtCoef
  have hs0 : (0 : Mat d) ≤ CFC.sqrt (A y) := CFC.sqrt_nonneg (A y)
  have h := (Matrix.nonneg_iff_posSemidef.mp hs0).isHermitian
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem sqrtCoef_mul_transpose {A : Vec d → Mat d} (hA : ∀ y, 0 ≤ A y) (y : Vec d) :
    sqrtCoef A y * (sqrtCoef A y).transpose = A y := by
  rw [transpose_sqrtCoef]
  exact CFC.sqrt_mul_sqrt_self (A y) (hA y)

theorem continuous_sqrtCoef {A : Vec d → Mat d} (hA : Continuous A) (h0 : ∀ y, 0 ≤ A y) :
    Continuous (sqrtCoef A) :=
  CFC.continuousOn_sqrt.comp_continuous hA h0

theorem measurable_sqrtCoef {A : Vec d → Mat d} (hA : Continuous A) (h0 : ∀ y, 0 ≤ A y) :
    Measurable (sqrtCoef A) :=
  (continuous_sqrtCoef hA h0).measurable

/-- The entries of a factor `σ` with `σ σᵀ = A` are bounded by the roots of the diagonal of `A`. -/
theorem abs_entry_le_sqrt_diag {σ A : Mat d} (h : σ * σ.transpose = A) (i j : Fin d) :
    |σ i j| ≤ Real.sqrt (A i i) := by
  refine Real.abs_le_sqrt ?_
  have hii : A i i = ∑ l, σ i l ^ 2 := by
    rw [← h, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, sq]
  rw [hii]
  exact Finset.single_le_sum (f := fun l => σ i l ^ 2) (fun l _ => sq_nonneg _)
    (Finset.mem_univ j)

theorem abs_sqrtCoef_le {A : Vec d → Mat d} (hA : ∀ y, 0 ≤ A y) {M : ℝ}
    (hM : ∀ y i, A y i i ≤ M) (y : Vec d) (i j : Fin d) :
    |sqrtCoef A y i j| ≤ Real.sqrt M :=
  (abs_entry_le_sqrt_diag (sqrtCoef_mul_transpose hA y) i j).trans (Real.sqrt_le_sqrt (hM y i))

end EinsteinFull.StroockVaradhan
