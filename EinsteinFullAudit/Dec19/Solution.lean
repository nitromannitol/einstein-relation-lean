import EinsteinFull.Dec19.Closing

/-!
# The results of the revised version: the solution

The statements below are the statements of `Challenge.lean`, word for word. They are elaborated here in
the environment of the library, where the definitions that they use are the library's own; each proof
applies the theorem of the same name in `EinsteinFull.Dec19.Closing`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

-- One statement writes its type out, with `Lp ℂ 2`. The proof of `1 ≤ 2` that this type contains is
-- fixed to the instance of Mathlib, so that the challenge and the solution elaborate the same type.
attribute [local instance 10000] fact_one_le_two_ennreal

/-- The expansion of the velocity in powers of the force. -/
theorem _root_.EinsteinFullAudit.Dec19.velocityExpansion : VelocityExpansionStatement :=
  EinsteinFull.Dec19.Closing.velocityExpansion

/-- The velocity divided by the force differs from the diffusivity in the direction of the force by
at most a constant times the force. -/
theorem _root_.EinsteinFullAudit.Dec19.mobilityRate : MobilityRateStatement :=
  EinsteinFull.Dec19.Closing.mobilityRate

/-- For every complex force the semigroup is the expectation of the observation along the path of
the time-changed diffusion without force times the exponential weight. -/
theorem _root_.EinsteinFullAudit.Dec19.pathFormula : PathFormulaStatement :=
  EinsteinFull.Dec19.Closing.pathFormula

/-- The velocity and the clock rate in terms of the correlation kernels. -/
theorem _root_.EinsteinFullAudit.Dec19.correlationRepresentation : CorrelationRepresentationStatement :=
  EinsteinFull.Dec19.Closing.correlationRepresentation

/-- The profile of the correlation kernels. -/
theorem _root_.EinsteinFullAudit.Dec19.correlationProfile : CorrelationProfileStatement :=
  EinsteinFull.Dec19.Closing.correlationProfile

/-- The tail of the correlation kernels. -/
theorem _root_.EinsteinFullAudit.Dec19.correlationTail : CorrelationTailStatement :=
  EinsteinFull.Dec19.Closing.correlationTail

/-- The expansion of the time integrals of the correlation kernels. -/
theorem _root_.EinsteinFullAudit.Dec19.correlationIntegralExpansion : CorrelationIntegralExpansionStatement :=
  EinsteinFull.Dec19.Closing.correlationIntegralExpansion

/-- The evolved fields are entire functions of the force and bounded for bounded times and
forces. -/
theorem _root_.EinsteinFullAudit.Dec19.evolvedFieldAnalytic : EvolvedFieldAnalyticStatement :=
  EinsteinFull.Dec19.Closing.evolvedFieldAnalytic

/-- Decay of the Gaussian averages of the evolved fields. -/
theorem _root_.EinsteinFullAudit.Dec19.smoothedFieldDecay : SmoothedFieldDecayStatement :=
  EinsteinFull.Dec19.Closing.smoothedFieldDecay

/-- Decay of the Gaussian averages of the centered fluxes. -/
theorem _root_.EinsteinFullAudit.Dec19.smoothedFluxDecay : SmoothedFluxDecayStatement :=
  EinsteinFull.Dec19.Closing.smoothedFluxDecay

/-- Comparison of the evolved fields with their approximation, for every exponent with which the
centered fluxes decay. -/
theorem _root_.EinsteinFullAudit.Dec19.fieldComparison : FieldComparisonStatement :=
  EinsteinFull.Dec19.Closing.fieldComparison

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
            (t : ℝ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4 - δ / (d : ℝ)) :=
  EinsteinFull.Dec19.Closing.smoothedFluxDecay_and_fieldComparison d hd D

/-- The covariance at large scales. -/
theorem _root_.EinsteinFullAudit.Dec19.covarianceScaling : CovarianceScalingStatement :=
  EinsteinFull.Dec19.Closing.covarianceScaling

/-- The solution for the localized coefficients: values at points, their measurability, and the
distance to the evolved field. -/
theorem _root_.EinsteinFullAudit.Dec19.localizedSolution : LocalizedSolutionStatement :=
  EinsteinFull.Dec19.Closing.localizedSolution

/-- The local energy estimate. -/
theorem _root_.EinsteinFullAudit.Dec19.localEnergy : LocalEnergyStatement :=
  EinsteinFull.Dec19.Closing.localEnergy

/-- The distance of a field to its Gaussian averages. -/
theorem _root_.EinsteinFullAudit.Dec19.gaussianOscillation : GaussianOscillationStatement :=
  EinsteinFull.Dec19.Closing.gaussianOscillation

/-- Decay of the Gaussian averages of the weak fluxes. -/
theorem _root_.EinsteinFullAudit.Dec19.averagedFlux : AveragedFluxStatement :=
  EinsteinFull.Dec19.Closing.averagedFlux

/-- Decay of the correlation of two local observations. -/
theorem _root_.EinsteinFullAudit.Dec19.localMixing : LocalMixingStatement :=
  EinsteinFull.Dec19.Closing.localMixing

/-- The regeneration times and their moments. -/
theorem _root_.EinsteinFullAudit.Dec19.regenerationStructure : RegenerationStructureStatement :=
  EinsteinFull.Dec19.Closing.regenerationStructure

/-- Factorization at a regeneration time. -/
theorem _root_.EinsteinFullAudit.Dec19.regenerationFactorization : RegenerationFactorizationStatement :=
  EinsteinFull.Dec19.Closing.regenerationFactorization

/-- The distribution of the regeneration times. -/
theorem _root_.EinsteinFullAudit.Dec19.renewal : RenewalStatement :=
  EinsteinFull.Dec19.Closing.renewal

/-- An example in which the order of the first error term is optimal. -/
theorem _root_.EinsteinFullAudit.Dec19.sharpExample : SharpExampleStatement :=
  EinsteinFull.Dec19.Closing.sharpExample

/-- The `L¹` norms of the derivatives of the test functions grow at most like a Gaussian in the
rescaled force. -/
theorem _root_.EinsteinFullAudit.Dec19.leadingTestFunctionBound : LeadingTestFunctionBoundStatement :=
  EinsteinFull.Dec19.Closing.leadingTestFunctionBound

/-- The rescaling of the leading fields. -/
theorem _root_.EinsteinFullAudit.Dec19.leadingFieldRescaling : LeadingFieldRescalingStatement :=
  EinsteinFull.Dec19.Closing.leadingFieldRescaling

/-- The form of the profiles. -/
theorem _root_.EinsteinFullAudit.Dec19.leadingProfileForm : LeadingProfileFormStatement :=
  EinsteinFull.Dec19.Closing.leadingProfileForm

end EinsteinFull.Dec19
