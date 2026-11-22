import EinsteinFull.Calculus.C8BassFiltrationCompletion
import EinsteinFull.StroockVaradhan.EllipticWellPosed

/-!
# Bass continuous elliptic martingale-problem well-posedness

Exact source input: Bass, Diffusions and Elliptic Operators (1997), VI.4.3,
with VI.1 coefficient assumptions and V.1 completed canonical conventions.
Its application to the physical operator, to measurable families of environments
and to the weighted H¹ form is proved in this repository.
-/

open EinsteinRelation MeasureTheory

namespace EinsteinFull.External

/-- Bass VI.4.3: continuous symmetric uniformly elliptic diffusion coefficients
and bounded measurable drift give a unique completed canonical martingale-
problem law from every starting point, with the literal source quantifiers. -/
theorem bass_continuous_elliptic_well_posed (d : ℕ) (hd : 1 ≤ d) (Λ₁ Λ₂ : ℝ) (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂) (a : Vec d → Mat d) (b : Vec d → Vec d) (ha : Measurable a) (hb : Measurable b) (hsym : ∀ x, (a x).transpose = a x) (hell : ∀ x ξ, Λ₁ * euclideanSq ξ ≤ dot ξ ((a x).mulVec ξ) ∧ dot ξ ((a x).mulVec ξ) ≤ Λ₁⁻¹ * euclideanSq ξ) (hbound : ∀ x i, |b x i| ≤ Λ₂) (hcont : Continuous a) : ∀ x : Vec d, ∃! P : Measure (Bass.Path d), Bass.Completion.SolvesMartingaleProblem a b x P := by
  have _hΛ₂ : 0 ≤ Λ₂ := hΛ₂.le
  intro x
  have haM : ∀ y i j, |a y i j| ≤ Λ₁⁻¹ := fun y =>
    StroockVaradhan.abs_entry_le_of_quadratic (hsym y) (inv_nonneg.mpr hΛ₁.le)
      (fun ξ => (mul_nonneg hΛ₁.le (by
        have : euclideanSq ξ = ∑ k, ξ k * ξ k := rfl
        rw [this]
        exact Finset.sum_nonneg fun k _ => mul_self_nonneg _)).trans (hell y ξ).1)
      (fun ξ => (hell y ξ).2)
  have hfrozen := StroockVaradhan.existsUnique_solvesMartingaleProblem_elliptic
    (by omega) hcont hsym hΛ₁ hell hb hbound x
  obtain ⟨P, hP, huniq⟩ := (Bass.unique_solution_iff_frozen ha hb haM hbound x).mpr hfrozen
  exact ⟨P, (Bass.Completion.solvesMartingaleProblem_iff ha hb haM hbound).mpr hP,
    fun Q hQ => huniq Q ((Bass.Completion.solvesMartingaleProblem_iff ha hb haM hbound).mp hQ)⟩

end EinsteinFull.External
