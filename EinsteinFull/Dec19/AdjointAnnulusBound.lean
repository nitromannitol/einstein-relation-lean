import EinsteinFull.Dec19.AdjointLocalSup
import EinsteinFull.Dec19.AdjointOffDiagonal
import EinsteinFull.Dec19.AdjointSummation

/-! Bound of the physical transpose evolution on bounded data supported in an
annulus, for one fixed continuous elliptic field. -/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace EinsteinFull
open EinsteinRelation

/-- Data of size `M` supported on the annulus of index `j` at scale `√t` give,
near the centre, a value of size `M` with a Gaussian factor in `j`. -/
theorem transpose_annulus_bound (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ A : C(Vec d, Mat d), (∀ x, S5Elliptic (A x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalComplexTransposeSemigroup (fun x => A x) i ζ P Pdag →
    ∀ t : ℝ≥0, 0 < (t : ℝ) → ∀ (x : Vec d) (j : ℕ) (M : ℝ), 0 ≤ M →
    ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ᵐ y ∂volume, ¬ ((j : ℝ) * √(t : ℝ) ≤ euclideanNorm (y - x) ∧
          euclideanNorm (y - x) < ((j : ℝ) + 1) * √(t : ℝ)) → f y = 0) →
      (∀ᵐ y ∂volume, ‖f y‖ ≤ M) →
      ∀ᵐ y ∂volume, euclideanNorm (y - x) ≤ c * min (√(t : ℝ)) 1 →
        ‖(Pdag t f) y‖ ≤ C * (1 + ‖ζ‖ * √(t : ℝ)) ^ d * (1 + (j : ℝ)) ^ d *
          Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ) - c * (j : ℝ) ^ 2) * M := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hsup⟩ := adj_local_sup d Λ hΛ
  obtain ⟨C, c, hC, hc, h⟩ := adj_annulus_of_local d Λ C₀ c₀ hΛ hC₀ hc₀
  refine ⟨C, c, hC, hc, ?_⟩
  intro A hA i ζ hζ P Pdag hP
  have hmeas : ∀ a b, Measurable fun y => A y a b := fun a b =>
    (A.continuous.matrix_elem a b).measurable
  exact h ζ hζ Pdag (hsup A hA i ζ P Pdag hP)
    (fun x s q R ρ hq f hf => adj_offdiag_transpose hA hmeas i ζ hP x s q R ρ hq f hf)

end EinsteinFull

#print axioms EinsteinFull.transpose_annulus_bound
