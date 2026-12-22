import EinsteinFull.Frozen.IndexedEndpoint
import EinsteinFull.Blueprint.G3.Proofs.W2Queue0430
import EinsteinFull.Calculus.ComplexTransposeSupport
import EinsteinFull.Blueprint.Roots.Proofs.CLTExpansionRoot

/-!
# The correlations as pairings of two fields at half time

For every complex force and every time, each correlation is the bilinear pairing of the transposed
field at half the time with the velocity or clock field at half the time, and the transposed field
has mean zero.
-/

open MeasureTheory
open scoped NNReal

namespace EinsteinFull

open EinsteinRelation

/-- The half-time formula for the velocity and clock correlations, with no restriction on the
complex force or the time, together with the vanishing mean of the transposed field. -/
theorem correlation_half_time {d : ℕ} (hd : 2 ≤ d) {D : StructuralData d}
    {Q : EnvironmentLaw d D.ellipticity D.dependenceRange} {hQ : HasSmoothBounds D Q}
    {β : Fin d → Lp ℂ 2 (reducedLaw Q)} (hβ : IsReducedDriftObservation Q hQ β)
    (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q)) (μ : Lp ℂ 2 (reducedLaw Q)) (ζ : ℂ)
    {P Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)}
    (hP : IsComplexEnvironmentSemigroup Q ⟨0, by omega⟩ ζ P)
    (hPdag : IsComplexTransposeSemigroup Q P Pdag) (t : ℝ≥0) :
    (∀ i : Fin d, velocityCorrelation Q ⟨0, by omega⟩ i ζ P β a t =
      ∫ ω, indexedEndpoint hd Q (.inr true) ζ P Pdag β a μ (t / 2) ω *
        indexedEndpoint hd Q (.inl i) ζ P Pdag β a μ (t / 2) ω ∂reducedLaw Q) ∧
    clockCorrelation Q ⟨0, by omega⟩ ζ P β μ t =
      (∫ ω, indexedEndpoint hd Q (.inr true) ζ P Pdag β a μ (t / 2) ω *
        indexedEndpoint hd Q (.inr false) ζ P Pdag β a μ (t / 2) ω ∂reducedLaw Q) ∧
    (∫ ω, indexedEndpoint hd Q (.inr true) ζ P Pdag β a μ (t / 2) ω ∂reducedLaw Q) = 0 := by
  have h := Blueprint.w2Pairing_correlations a μ hβ ⟨0, by omega⟩ ζ hP hPdag (t / 2)
  rw [mul_div_cancel₀ t (two_ne_zero)] at h
  exact ⟨h.2.1, h.2.2, h.1⟩

/-- Every family of bounded operators on the complex `L²` space, in particular every forced
semigroup, has a bilinear transpose. -/
theorem exists_complexTransposeSemigroup {d : ℕ} {Λ₀ r₀ : ℝ} (Q : EnvironmentLaw d Λ₀ r₀)
    (P : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q)) :
    ∃ Pdag : ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsComplexTransposeSemigroup Q P Pdag :=
  ⟨fun t => complexL2Transpose (reducedLaw Q) (P t),
    fun t f g => integral_complexL2Transpose (reducedLaw Q) (P t) f g⟩

/-- The drift, coefficient and clock observations and the joint observation of a smooth
environment law exist. -/
theorem exists_reducedObservations {d : ℕ} (D : StructuralData d)
    (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q) :
    ∃ (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)) (Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q)),
      IsReducedDriftObservation Q hQ β ∧ IsReducedCoefficientObservation Q a ∧
        IsReducedClockObservation Q μ ∧ IsJointObservation Q Z :=
  Blueprint.tExpansion_observations D Q hQ

/-- The joint observation of a smooth environment law exists. -/
theorem exists_isJointObservation {d : ℕ} {D : StructuralData d}
    {Q : EnvironmentLaw d D.ellipticity D.dependenceRange} (hQ : HasSmoothBounds D Q) :
    ∃ Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q), IsJointObservation Q Z := by
  obtain ⟨_, _, _, Z, _, _, _, hZ⟩ := exists_reducedObservations D Q hQ
  exact ⟨Z, hZ⟩

end EinsteinFull
