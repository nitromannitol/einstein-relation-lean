import EinsteinFullAudit.Vocabulary.EinsteinFull.Dec19.Statements

/-!
# The results of the revised version: Mathlib-only statements

The 25 results of the revised version of the paper of Ahmed Bou-Rabee and Ruizhe Xu, stated with every
definition that they use. This file
imports only Mathlib and the files under `Vocabulary/`, which restate the library definitions under their
library names; each theorem has the intentional `sorry` of the challenge. `Solution.lean` proves the same
theorems from the library, and the comparator checks that the statements, and every definition they depend
on, are identical.

Each statement is a proposition defined in `Vocabulary/EinsteinFull/Dec19/Statements.lean`, where its doc
comment says what it asserts. One theorem writes its type out: it says that the decay of the centered
fluxes and the comparison of the evolved fields hold with the same exponent. Each proof uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

-- One statement writes its type out, with `Lp ℂ 2`. The proof of `1 ≤ 2` that this type contains is
-- fixed to the instance of Mathlib, so that the challenge and the solution elaborate the same type.
attribute [local instance 10000] fact_one_le_two_ennreal

/-- The expansion of the velocity in powers of the force. -/
theorem _root_.EinsteinFullAudit.Dec19.velocityExpansion : VelocityExpansionStatement := by
  sorry

/-- The velocity divided by the force differs from the diffusivity in the direction of the force by
at most a constant times the force. -/
theorem _root_.EinsteinFullAudit.Dec19.mobilityRate : MobilityRateStatement := by
  sorry

/-- For every complex force the semigroup is the expectation of the observation along the path of
the time-changed diffusion without force times the exponential weight. -/
theorem _root_.EinsteinFullAudit.Dec19.pathFormula : PathFormulaStatement := by
  sorry

/-- The velocity and the clock rate in terms of the correlation kernels. -/
theorem _root_.EinsteinFullAudit.Dec19.correlationRepresentation : CorrelationRepresentationStatement := by
  sorry

/-- The profile of the correlation kernels. -/
theorem _root_.EinsteinFullAudit.Dec19.correlationProfile : CorrelationProfileStatement := by
  sorry

/-- The tail of the correlation kernels. -/
theorem _root_.EinsteinFullAudit.Dec19.correlationTail : CorrelationTailStatement := by
  sorry

/-- The expansion of the time integrals of the correlation kernels. -/
theorem _root_.EinsteinFullAudit.Dec19.correlationIntegralExpansion : CorrelationIntegralExpansionStatement := by
  sorry

/-- The evolved fields are entire functions of the force and bounded for bounded times and
forces. -/
theorem _root_.EinsteinFullAudit.Dec19.evolvedFieldAnalytic : EvolvedFieldAnalyticStatement := by
  sorry

/-- Decay of the Gaussian averages of the evolved fields. -/
theorem _root_.EinsteinFullAudit.Dec19.smoothedFieldDecay : SmoothedFieldDecayStatement := by
  sorry

/-- Decay of the Gaussian averages of the centered fluxes. -/
theorem _root_.EinsteinFullAudit.Dec19.smoothedFluxDecay : SmoothedFluxDecayStatement := by
  sorry

/-- Comparison of the evolved fields with their approximation, for every exponent with which the
centered fluxes decay. -/
theorem _root_.EinsteinFullAudit.Dec19.fieldComparison : FieldComparisonStatement := by
  sorry

/-- The decay of the centered fluxes and the comparison of the evolved fields hold with the same
exponent `δ`, which depends only on the data. -/
theorem _root_.EinsteinFullAudit.Dec19.smoothedFluxDecay_and_fieldComparison (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ (δ C₀ C : ℝ), 0 < δ ∧ δ < 1 / 2 ∧ 0 < C₀ ∧ 0 < C ∧
    ∀ (Q : EnvironmentLaw d D.ellipticity D.dependenceRange) (hQ : HasSmoothBounds D Q)
      (β : Fin d → Lp ℂ 2 (reducedLaw Q)) (a : Fin d → Fin d → Lp ℂ 2 (reducedLaw Q))
      (μ : Lp ℂ 2 (reducedLaw Q)), IsObservationTriple Q hQ β a μ →
    ∀ P Pdag : ℂ → ℝ≥0 → Lp ℂ 2 (reducedLaw Q) →L[ℂ] Lp ℂ 2 (reducedLaw Q),
      IsEvolutionPair hd Q P Pdag →
      SmoothedFluxDecay hd Q P Pdag β a μ δ C₀ ∧
      ∀ Z : JointObservationIndex d → Lp ℂ 2 (reducedLaw Q), IsJointObservation Q Z →
      ∀ (ν : EndpointIndex d) (ζ : ℂ), ‖ζ‖ ≤ 2 → ∀ (t : ℝ≥0) (ht : 4 ≤ (t : ℝ)),
        ‖indexedEndpoint hd Q ν ζ (P ζ) (Pdag ζ) β a μ (t / 2) -
            modelEndpoint hd Q Z ν ((t : ℝ) / 2) (by linarith) ζ‖ ≤
          C * Real.exp (C * ‖ζ‖ ^ 2 * (t : ℝ)) *
            (t : ℝ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) := by
  sorry

/-- The covariance at large scales. -/
theorem _root_.EinsteinFullAudit.Dec19.covarianceScaling : CovarianceScalingStatement := by
  sorry

/-- The solution for the localized coefficients: values at points, their measurability, and the
distance to the evolved field. -/
theorem _root_.EinsteinFullAudit.Dec19.localizedSolution : LocalizedSolutionStatement := by
  sorry

/-- The local energy estimate. -/
theorem _root_.EinsteinFullAudit.Dec19.localEnergy : LocalEnergyStatement := by
  sorry

/-- The distance of a field to its Gaussian averages. -/
theorem _root_.EinsteinFullAudit.Dec19.gaussianOscillation : GaussianOscillationStatement := by
  sorry

/-- Decay of the Gaussian averages of the weak fluxes. -/
theorem _root_.EinsteinFullAudit.Dec19.averagedFlux : AveragedFluxStatement := by
  sorry

/-- Decay of the correlation of two local observations. -/
theorem _root_.EinsteinFullAudit.Dec19.localMixing : LocalMixingStatement := by
  sorry

/-- The regeneration times and their moments. -/
theorem _root_.EinsteinFullAudit.Dec19.regenerationStructure : RegenerationStructureStatement := by
  sorry

/-- Factorization at a regeneration time. -/
theorem _root_.EinsteinFullAudit.Dec19.regenerationFactorization : RegenerationFactorizationStatement := by
  sorry

/-- The distribution of the regeneration times. -/
theorem _root_.EinsteinFullAudit.Dec19.renewal : RenewalStatement := by
  sorry

/-- An example in which the order of the first error term is optimal. -/
theorem _root_.EinsteinFullAudit.Dec19.sharpExample : SharpExampleStatement := by
  sorry

/-- The `L¹` norms of the derivatives of the test functions grow at most like a Gaussian in the
rescaled force. -/
theorem _root_.EinsteinFullAudit.Dec19.leadingTestFunctionBound : LeadingTestFunctionBoundStatement := by
  sorry

/-- The rescaling of the leading fields. -/
theorem _root_.EinsteinFullAudit.Dec19.leadingFieldRescaling : LeadingFieldRescalingStatement := by
  sorry

/-- The form of the profiles. -/
theorem _root_.EinsteinFullAudit.Dec19.leadingProfileForm : LeadingProfileFormStatement := by
  sorry

end EinsteinFull.Dec19
