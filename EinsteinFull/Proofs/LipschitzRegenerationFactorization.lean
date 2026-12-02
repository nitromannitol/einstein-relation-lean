import EinsteinFull.Closures.RootClosuresS3
import EinsteinFull.Regeneration.ReducedCoupling

/-! Appendix regeneration factorization under the structural environment assumptions. -/

open MeasureTheory EinsteinRelation
open scoped NNReal ENNReal

namespace EinsteinFull.Proofs

/-- The two Appendix A.1 identities on a specified reduced coupling and its
positive-probability no-return conditioning. -/
def RegenerationFactorizationAt
    {d : ℕ} (hd : 2 ≤ d) {Lambda range : ℝ} (Q : EnvironmentLaw d Lambda range)
    (lam l delta : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1)
    (P : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l delta h₀.le h₁ P K)
    (hD : Regeneration.annealedCoupledLaw Q.measure K
      (regenerationNoReturn hd (l / lam)) ≠ 0) : Prop :=
    ∀ (Φ : Regeneration.FutureState d (Regeneration.Renewal.forceCoord hd) (l / lam) → ℝ),
    Measurable Φ → Regeneration.BoundedRealTest Φ →
    ∀ μ ∈ ({Regeneration.annealedCoupledLaw Q.measure K,
      regenerationConditionedLaw hd Q lam l K hK.1 hD} :
        Set (Measure (FieldPair d × Regeneration.CoupledSample d))),
      (∀ k : ℕ, 1 ≤ k →
        (∫ ωz, Φ (regenerationRecord hd lam l k ωz) ∂μ) =
          ∫ ωz, Φ (regenerationRecord hd lam l 0 ωz)
            ∂regenerationConditionedLaw hd Q lam l K hK.1 hD) ∧
      (∀ (F : FieldPair d → ℝ),
        Measurable[localSigma {x : Vec d | euclideanNorm x < l / lam}] F →
        Regeneration.BoundedRealTest F →
        ∀ (n : ℕ), 2 ≤ n → ∀ H : Regeneration.CoupledSample d → ℝ,
        Measurable[Regeneration.finiteHistorySigma
          (Regeneration.Renewal.regenDelta lam) (n - 1)] H →
        Regeneration.BoundedRealTest H →
        (∫ ωz in {ωz | regenerationTime hd lam l 1 ωz.2 =
          (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
          F ωz.1 * H ωz.2 * Φ (regenerationRecord hd lam l 1 ωz) ∂μ) =
        (∫ ωz in {ωz | regenerationTime hd lam l 1 ωz.2 =
          (((n : ℝ≥0) * Regeneration.Renewal.regenDelta lam : ℝ≥0) : ℝ≥0∞)},
          F ωz.1 * H ωz.2 ∂μ) *
        ∫ ωz, Φ (regenerationRecord hd lam l 0 ωz)
          ∂regenerationConditionedLaw hd Q lam l K hK.1 hD)

/-- Lemma A.1 (`app:factorization`) for the supplied reduced split coupling
under the standing environment law of Assumption 1.1. -/
theorem regeneration_factorization_of_environmentLaw :
  ∀ (d : ℕ) (hd : 2 ≤ d) (Lambda range : ℝ)
    (Q : EnvironmentLaw d Lambda range) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1)
    (l δ : ℝ) (_hl : 0 < l) (_hsep : range < 2 * l) (_hδ₀ : 0 < δ) (_hδ₁ : δ < 1)
    (P : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d)
    (hK : IsRegenerationCoupling hd Q lam l δ h₀.le h₁ P K)
    (hD : Regeneration.annealedCoupledLaw Q.measure K
      (regenerationNoReturn hd (l / lam)) ≠ 0),
    RegenerationFactorizationAt hd Q lam l δ h₀ h₁ P K hK hD := by
  intro d hd Lambda range Q lam h₀ h₁ l delta hl hsep hdelta₀ hdelta₁ P K hK hD
  exact (Blueprint.cls3_cl_node_app_u3A_factorization_u23_condition_u2D_iterate
    d hd Lambda range Q lam h₀ h₁ l delta hl hsep hdelta₀ hdelta₁ P K hK hD).2.2


/-- The reduced coupling and positive no-return mass for Appendix A.1 are supplied
by the structural environment law. -/
theorem exists_reduced_regeneration_factorization_of_environmentLaw
    (d : ℕ) (hd : 2 ≤ d) (Lambda range : ℝ) :
    ∃ L : ℝ, 0 < L ∧ range < 2 * L ∧
    ∀ l : ℝ, L ≤ l → ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
    ∀ (Q : EnvironmentLaw d Lambda range) (lam : ℝ) (h₀ : 0 < lam) (h₁ : lam ≤ 1),
      ∃ (P : QuenchedPathLaws d) (K : Regeneration.CoupledQuenchedLaws d),
        ∃ hK : IsRegenerationCoupling hd Q lam l delta h₀.le h₁ P K,
        ∃ hD : Regeneration.annealedCoupledLaw Q.measure K
          (regenerationNoReturn hd (l / lam)) ≠ 0,
          RegenerationFactorizationAt hd Q lam l delta h₀ h₁ P K hK hD := by
  obtain ⟨L, hL, hsep, hcouple⟩ :=
    Regeneration.full_range_reduced_coupling_nonreturn d hd Lambda range
  refine ⟨L, hL, hsep, ?_⟩
  intro l hl
  obtain ⟨delta, hd₀, hd₁, hcouple⟩ := hcouple l hl
  refine ⟨delta, hd₀, hd₁, ?_⟩
  intro Q lam h₀ h₁
  obtain ⟨P, K, hK, hD⟩ := hcouple Q lam h₀ h₁
  exact ⟨P, K, hK, hD,
    regeneration_factorization_of_environmentLaw d hd Lambda range Q lam h₀ h₁ l delta
      (hL.trans_le hl) (hsep.trans_le (by gcongr)) hd₀ hd₁ P K hK hD⟩

end EinsteinFull.Proofs
