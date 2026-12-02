import EinsteinFull.Proofs.LipschitzLocalMixing
import EinsteinFull.Calculus.ComplexForceSemigroupSupport

/-! Growing-support mixing for the canonical forced evolution. -/

open MeasureTheory EinsteinRelation
open scoped ENNReal NNReal

namespace EinsteinFull.Proofs

/-- The growing-support covariance estimate for the canonical forced
environment evolution under Assumption 1.1. -/
theorem forced_evolution_local_mixing_of_environmentLaw
    (d : ℕ) (hd : 2 ≤ d) (Lambda range : ℝ) :
    ∃ l p c C lam₀ : ℝ,
      0 < l ∧ range < 2 * l ∧ 2 ≤ p ∧ 0 < c ∧ 0 < C ∧ 0 < lam₀ ∧ lam₀ ≤ 1 ∧
      ∀ (Q : EnvironmentLaw d Lambda range) (lam : ℝ), 0 < |lam| → |lam| ≤ lam₀ →
        ∀ A : ℝ, l ≤ A → ∀ F G : Lp ℂ 2 (reducedLaw Q),
          IsRealLocalObservation Q (A / |lam|) F →
          IsRealLocalObservation Q (A / |lam|) G →
          MemLp (F : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
          MemLp (G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q) →
          (∫ ω, F ω ∂reducedLaw Q) = 0 → ∀ t : ℝ≥0,
          ‖∫ ω, F ω * forcedComplexEvolution Q ⟨0, by omega⟩ (lam : ℂ) t G ω
            ∂reducedLaw Q‖ ≤
            C * Real.exp (C * A - c * lam ^ 2 * (t : ℝ)) *
              (eLpNorm (F : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal *
              (eLpNorm (G : FieldPair d → ℂ) (ENNReal.ofReal p) (reducedLaw Q)).toReal := by
  obtain ⟨l, p, c, C, lam₀, hl, hsep, hp, hc, hC, hlam₀, hlam₁, hmix⟩ :=
    local_mixing_of_environmentLaw d hd Lambda range
  refine ⟨l, p, c, C, lam₀, hl, hsep, hp, hc, hC, hlam₀, hlam₁, ?_⟩
  intro Q lam hlam hsmall
  exact hmix Q lam hlam hsmall _ (isComplexEnvironmentSemigroup_forcedComplexEvolution Q _ _)

end EinsteinFull.Proofs
