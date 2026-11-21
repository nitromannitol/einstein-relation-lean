import EinsteinFull.StroockVaradhan.HeatSemigroup
import EinsteinFull.StroockVaradhan.TranslationAverage
import PDEFoundation.Analysis.LocalDivergenceIBP
import PDEFoundation.Sobolev.H1.Smooth
import PDEFoundation.Geometry.ConvexDomain
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Rescaled derivatives of smooth functions as weak solutions

For a smooth `w`, `R > 0` and a coordinate `k`, the function `u(y) = ∂ₖ w(R y)` solves
`-Δ u = div F` weakly on the Euclidean unit ball with `F = -R (Δ w)(R ·) eₖ`, because third
derivatives of `w` are symmetric.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem D2_symm {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : Vec d) :
    D2 f i j x = D2 f j i x := by
  rw [D2_eq_fderiv_fderiv hf, D2_eq_fderiv_fderiv hf]
  exact ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)) _ _

theorem contDiff_D1 {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (D1 f j) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem contDiff_D2 {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (D2 f i j) :=
  contDiff_D1 (contDiff_D1 hf j) i

/-- Third derivatives commute: `∂ᵢ∂ᵢ∂ₖ w = ∂ₖ∂ᵢ∂ᵢ w`. -/
theorem D1_D2_symm {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (i k : Fin d) (z : Vec d) :
    D1 (D2 w i k) i z = D1 (D2 w i i) k z := by
  have h2 : ContDiff ℝ 2 w := contDiff_two_of_top hw
  have hfun : D2 w i k = D2 w k i := funext fun y => D2_symm h2 i k y
  rw [hfun]
  change D2 (D1 w i) i k z = D2 (D1 w i) k i z
  exact D2_symm (contDiff_two_of_top (contDiff_D1 hw i)) i k z

/-- The coordinate derivative of a rescaled function. -/
theorem D1_comp_smul {f : Vec d → ℝ} (hf : Differentiable ℝ f) (R : ℝ) (i : Fin d) (y : Vec d) :
    D1 (fun y => f (R • y)) i y = R * D1 f i (R • y) := by
  have h1 : HasFDerivAt (fun y : Vec d => R • y) (R • ContinuousLinearMap.id ℝ (Vec d)) y :=
    (hasFDerivAt_id y).const_smul R
  have h2 := (hf (R • y)).hasFDerivAt.comp y h1
  show fderiv ℝ (fun y => f (R • y)) y (unitVector i) = _
  rw [show (fun y => f (R • y)) = f ∘ (fun y : Vec d => R • y) from rfl, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  rfl

end EinsteinFull.StroockVaradhan
