import EinsteinFull.StroockVaradhan.MPLimit

/-!
# Well-posedness for coefficients close to a constant positive definite matrix

For a symmetric positive definite `A₀` there is `κ > 0` such that, for a bounded measurable
dispersion `σ` whose diffusion matrix `σ σᵀ` is uniformly continuous and uniformly within `κ` of
`A₀`, and a bounded uniformly continuous drift `β`, the martingale problem from every point has
exactly one solution: existence from limits of Euler laws, uniqueness from the perturbation
argument after a linear change of variables.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace EinsteinFull.StroockVaradhan
open EinsteinRelation

variable {d : ℕ}

theorem bddCoef_sigma {σ : Vec d → Mat d} {β : Vec d → Vec d} (hσ : Measurable σ)
    (hβ : Measurable β) {Mσ Mβ : ℝ} (hσ0 : 0 ≤ Mσ) (hσb : ∀ y i j, |σ y i j| ≤ Mσ)
    (hβb : ∀ y i, |β y i| ≤ Mβ) :
    BddCoef (fun y => σ y * (σ y).transpose) β (d * (Mσ * Mσ) + |Mβ|) where
  Am i j := by
    have hσe : ∀ i l, Measurable fun y => σ y i l := fun i l =>
      (continuous_id.matrix_elem i l).measurable.comp hσ
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun l _ => (hσe i l).mul (hσe j l)
  bm k := (measurable_pi_apply k).comp hβ
  Ab y i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : |∑ l, σ y i l * σ y j l| ≤ d * (Mσ * Mσ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l, |σ y i l * σ y j l| ≤ ∑ _l : Fin d, Mσ * Mσ := Finset.sum_le_sum fun l _ => by
            rw [abs_mul]
            exact mul_le_mul (hσb _ _ _) (hσb _ _ _) (abs_nonneg _) hσ0
        _ = d * (Mσ * Mσ) := by simp
    have h2 : 0 ≤ |Mβ| := abs_nonneg _
    linarith
  bb y k := by
    have h1 : 0 ≤ d * (Mσ * Mσ) := by positivity
    have h2 : |β y k| ≤ |Mβ| := (hβb y k).trans (le_abs_self _)
    linarith

/-- Well-posedness from every point for coefficients close to a constant positive definite
matrix. -/
theorem exists_wellPosed_close_to_constant (hd : 0 < d) {A₀ : Mat d}
    (hsym : A₀.transpose = A₀) (hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A₀.mulVec ξ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {σ : Vec d → Mat d} {β : Vec d → Vec d} {Mσ Mβ : ℝ}, Measurable σ →
      Measurable β → 0 ≤ Mσ → (∀ y i j, |σ y i j| ≤ Mσ) → (∀ y i, |β y i| ≤ Mβ) →
      (∀ i j, UniformContinuous fun y => (σ y * (σ y).transpose) i j) →
      (∀ i, UniformContinuous fun y => β y i) →
      (∀ y i j, |(σ y * (σ y).transpose) i j - A₀ i j| ≤ κ) → ∀ x : Vec d,
        ∃! P : Measure (Path d), SolvesMartingaleProblem
          (External.Draft.svGenerator (fun y => σ y * (σ y).transpose) β) x P := by
  obtain ⟨κ, hκ, huniq⟩ := exists_uniqueness_of_close_to_constant hd hsym hpos
  refine ⟨κ, hκ, fun {σ β Mσ Mβ} hσ hβ hσ0 hσb hβb hσu hβu hclose x => ?_⟩
  have hbdd := bddCoef_sigma hσ hβ hσ0 hσb hβb
  obtain ⟨P, hP⟩ := exists_solvesMPLaw_dirac hσ hβ hσ0 hσb hβb hσu hβu x
  refine ⟨P, solves_of_solvesMPLaw_dirac hbdd hP, fun Q hQ => ?_⟩
  exact huniq hbdd hσu hclose (solvesMPLaw_dirac_of_solves hQ) hP

end EinsteinFull.StroockVaradhan
