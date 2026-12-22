import EinsteinFull.Dec19.Definitions
import EinsteinFull.Regeneration.ReducedCoupling
import EinsteinFull.Work.W5.StructuralRegenerationMomentsProof
import EinsteinFull.Work.W5.UniformLatticeRenewalProof

/-!
# The common setting of the regeneration statements

For every scale above a threshold that depends only on the structural data there is a coupling, and
for every coupling at such a scale the event of no return has positive probability and the first
regeneration time is almost surely finite.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- One threshold for the existence of the coupling, the positivity of the probability of no return
and the finiteness of the first regeneration time. -/
theorem exists_regeneration_threshold (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ rStar : ℝ, 0 < rStar ∧ D.dependenceRange < 2 * rStar ∧ ∀ r₁ : ℝ, rStar ≤ r₁ →
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ RegenerationCouplingExists hd D r₁ δ₀) ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < 1 →
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange)
      (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1)
      (Y : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
      IsRegenerationCoupling hd Q lam r₁ δ₀ h₀.le h₁ Y K →
      annealedLaw Q K (regenerationNoReturn hd (r₁ / lam)) ≠ 0 ∧
      ∀ᵐ q ∂annealedLaw Q K, regenerationTime hd lam r₁ 1 q.2 ≠ ⊤ := by
  obtain ⟨L, hL, hsep, hex⟩ := Regeneration.full_range_reduced_coupling_nonreturn d hd
    D.ellipticity D.dependenceRange
  obtain ⟨L', hL', _, hmom⟩ := Work.W5.exists_structural_first_cycle_moments d hd
    D.ellipticity D.dependenceRange
  refine ⟨max L L', lt_of_lt_of_le hL (le_max_left _ _),
    lt_of_lt_of_le hsep (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)),
    fun r₁ hr => ⟨?_, ?_⟩⟩
  · obtain ⟨δ₀, hδ₀, hδ₁, h⟩ := hex r₁ ((le_max_left _ _).trans hr)
    refine ⟨δ₀, hδ₀, hδ₁, fun Q lam h₀ h₁ => ?_⟩
    obtain ⟨Y, K, hK, _⟩ := h Q lam h₀ h₁
    exact ⟨Y, K, hK⟩
  · intro δ₀ hδ₀ hδ₁ Q lam h₀ h₁ Y K hK
    obtain ⟨a, M, _, _, h⟩ := hmom r₁ ((le_max_right _ _).trans hr) δ₀ hδ₀ hδ₁
    obtain ⟨hD, _, hm, _⟩ := h Q lam h₀ h₁ Y K hK
    exact ⟨hD, Work.W5.regenerationTime_ne_top_ae_of_exponentialMoment hd lam r₁ a 1 _
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)⟩

end EinsteinFull.Dec19

#print axioms EinsteinFull.Dec19.exists_regeneration_threshold
