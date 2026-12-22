import EinsteinFull.Dec19.AdjointAnnulusBound
import EinsteinFull.Dec19.AdjointSummation

/-! Bound of the physical transpose evolution on bounded `L²` data, for one
fixed continuous elliptic field: the annulus bounds summed over the annuli. -/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace EinsteinFull
open EinsteinRelation

/-- The transpose evolution is bounded on bounded data, with no power of the
time. -/
theorem transpose_bounded_data (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ A : C(Vec d, Mat d), (∀ x, S5Elliptic (A x) Λ) →
    ∀ (i : Fin d) (ζ : ℂ), ‖ζ‖ ≤ 4 →
    ∀ P Pdag : ℝ≥0 → Lp ℂ 2 (volume : Measure (Vec d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Vec d)),
      IsPhysicalComplexTransposeSemigroup (fun x => A x) i ζ P Pdag →
    ∀ (t : ℝ≥0) (M : ℝ), 0 ≤ M →
    ∀ f : Lp ℂ 2 (volume : Measure (Vec d)),
      (∀ᵐ y ∂volume, ‖f y‖ ≤ M) →
      ∀ᵐ y ∂volume, ‖(Pdag t f) y‖ ≤ C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) * M := by
  obtain ⟨C, c, hC, hc, hann⟩ := transpose_annulus_bound d hd Λ hΛ
  obtain ⟨C', hC', h⟩ := adj_bounded_of_annulus d hd C c hC hc
  refine ⟨C', hC', ?_⟩
  intro A hA i ζ hζ P Pdag hP
  refine h ζ Pdag (fun f => ?_) (hann A hA i ζ hζ P Pdag hP)
  rw [hP.1]
  rfl

end EinsteinFull

#print axioms EinsteinFull.transpose_bounded_data
