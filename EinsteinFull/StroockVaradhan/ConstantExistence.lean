import EinsteinFull.StroockVaradhan.BrownianMP
import EinsteinFull.StroockVaradhan.CloseToConstant
import EinsteinFull.External.DFGW.StandardBrownian

/-!
# Existence for constant diffusion matrices

A symmetric positive definite matrix `A₀` has a symmetric invertible square root `R`. The image
under `γ ↦ R γ` of Brownian motion started from the image of `ν` under `R⁻¹` solves the
martingale problem for the constant coefficients `(A₀, 0)` with initial law `ν`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal MatrixOrder

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

/-- A symmetric positive definite matrix has a symmetric invertible square root. -/
theorem exists_symm_sqrt {A₀ : Mat d} (hsym : A₀.transpose = A₀)
    (hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A₀.mulVec ξ)) :
    ∃ R : Mat d, R.transpose = R ∧ R * R = A₀ ∧ IsUnit R.det := by
  have hD : A₀.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
    · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsym
    · simpa only [star_trivial, dot, dotProduct] using hpos x hx
  refine ⟨CFC.sqrt A₀, ?_, ?_, ?_⟩
  · have hs0 : (0 : Mat d) ≤ CFC.sqrt A₀ := CFC.sqrt_nonneg A₀
    have h := (Matrix.nonneg_iff_posSemidef.mp hs0).isHermitian
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · simpa only [sq] using CFC.sq_sqrt A₀ hD.posSemidef.nonneg
  · have h1 : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hD.isUnit
    rw [← show CFC.sqrt A₀ * CFC.sqrt A₀ = A₀ by
      simpa only [sq] using CFC.sq_sqrt A₀ hD.posSemidef.nonneg, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1

/-- Existence for constant symmetric positive definite diffusion matrices and zero drift, from
any initial law. -/
theorem exists_solvesMPLaw_const {A₀ : Mat d} (hsym : A₀.transpose = A₀)
    (hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A₀.mulVec ξ)) (ν : Measure (Vec d))
    [IsProbabilityMeasure ν] :
    ∃ P : Measure (Path d),
      SolvesMPLaw (External.Draft.svGenerator (fun _ => A₀) (fun _ => 0)) ν P := by
  obtain ⟨R, hRs, hRR, hdet⟩ := exists_symm_sqrt hsym hpos
  have hST : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdet
  have hTS : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
  have hW := External.DFGW.isBrownianLaw_independentBrownianPaths d
  set W := External.DFGW.independentBrownianPaths d
  have hSm : Measurable fun x : Vec d => R⁻¹.mulVec x := (matCLM R⁻¹).continuous.measurable
  have hTm : Measurable fun x : Vec d => R.mulVec x := (matCLM R).continuous.measurable
  set μ := ν.map fun x => R⁻¹.mulVec x with hμ
  have : IsProbabilityMeasure μ :=
    ⟨by rw [hμ, Measure.map_apply hSm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h0 := solvesMPLaw_brownian hW μ
  have h1 := solvesMPLaw_map_linPath bddCoef_one_zero hST hTS h0
  have eA : (fun z : Vec d => R * (fun _ : Vec d => (1 : Mat d)) (R⁻¹.mulVec z) * R.transpose) =
      fun _ => A₀ := by
    funext z
    simp only [Matrix.mul_one, hRs, hRR]
  have eb : (fun z : Vec d => R.mulVec ((fun _ : Vec d => (0 : Vec d)) (R⁻¹.mulVec z))) =
      fun _ => 0 := by
    funext z
    simp only [Matrix.mulVec_zero]
  have eμ : μ.map (fun x => R.mulVec x) = ν := by
    rw [hμ, Measure.map_map hTm hSm]
    have hid : (fun x : Vec d => R.mulVec x) ∘ (fun x => R⁻¹.mulVec x) = id := by
      funext x
      simp only [Function.comp_apply, Matrix.mulVec_mulVec, hTS, Matrix.one_mulVec, id]
    rw [hid, Measure.map_id]
  rw [eA, eb, eμ] at h1
  exact ⟨_, h1⟩

end EinsteinFull.StroockVaradhan
