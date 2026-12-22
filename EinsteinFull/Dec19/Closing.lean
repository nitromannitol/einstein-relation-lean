import EinsteinFull.Dec19.AveragedFluxProof
import EinsteinFull.Dec19.EvolvedFieldAnalyticProof
import EinsteinFull.Dec19.GaussianOscillation
import EinsteinFull.Dec19.LocalEnergy
import EinsteinFull.Dec19.MainTheorem
import EinsteinFull.Dec19.PathFormula
import EinsteinFull.Dec19.RegenerationFactorization
import EinsteinFull.Dec19.RegenerationStructureAssembly
import EinsteinFull.Dec19.RenewalGeneratingFunctionProof
import EinsteinFull.Dec19.SharpExampleProof

/-!
# The numbered results

One theorem for each proposition of `Statements`, in the order of the paper. No theorem of this file
has a hypothesis that is not part of the proposition.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace EinsteinFull.Dec19.Closing

open EinsteinRelation

/-! ## The velocity -/

/-- The expansion of the velocity in powers of the force. -/
theorem velocityExpansion : VelocityExpansionStatement :=
  velocityExpansion_by_kernels

/-- The velocity divided by the force differs from the diffusivity in the direction of the force by
at most a constant times the force. -/
theorem mobilityRate : MobilityRateStatement :=
  mobilityRate_by_kernels

/-- For every complex force the semigroup is the expectation of the observation along the path of
the time-changed diffusion without force times the exponential weight. -/
theorem pathFormula : PathFormulaStatement :=
  semigroup_eq_integral_exponentialWeight

/-! ## The correlation kernels -/

/-- The velocity and the clock rate in terms of the correlation kernels. -/
theorem correlationRepresentation : CorrelationRepresentationStatement :=
  correlationRepresentation_proved

/-- The profile of the correlation kernels. -/
theorem correlationProfile : CorrelationProfileStatement :=
  correlationProfile_by_comparison

/-- The tail of the correlation kernels. -/
theorem correlationTail : CorrelationTailStatement :=
  correlationTail_proved

/-- The expansion of the time integrals of the correlation kernels. -/
theorem correlationIntegralExpansion : CorrelationIntegralExpansionStatement :=
  correlationIntegralExpansion_by_comparison

/-! ## The evolved fields -/

/-- The evolved fields are entire functions of the force and bounded for bounded times and
forces. -/
theorem evolvedFieldAnalytic : EvolvedFieldAnalyticStatement :=
  evolvedFieldAnalytic_proved

/-- Decay of the Gaussian averages of the evolved fields. -/
theorem smoothedFieldDecay : SmoothedFieldDecayStatement :=
  Dec19.smoothedFieldDecay

/-- Decay of the Gaussian averages of the centered fluxes. -/
theorem smoothedFluxDecay : SmoothedFluxDecayStatement :=
  smoothedFluxDecay_proved

/-- Comparison of the evolved fields with their approximation, for every exponent with which the
centered fluxes decay. -/
theorem fieldComparison : FieldComparisonStatement :=
  fieldComparison_proved

/-- The decay of the centered fluxes and the comparison of the evolved fields hold with the same
exponent `δ`, which depends only on the data. -/
theorem smoothedFluxDecay_and_fieldComparison (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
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
  obtain ⟨δ, C₀, hδ, hδ', hC₀, hflux⟩ := smoothedFluxDecay_proved d hd D
  obtain ⟨C, hC, hcompare⟩ := fieldComparison_proved d hd D δ C₀ hδ hδ' hC₀
  refine ⟨δ, C₀, C, hδ, hδ', hC₀, hC, fun Q hQ β a μ hobs P Pdag hP => ?_⟩
  have h := hflux Q hQ β a μ hobs P Pdag hP
  exact ⟨h, hcompare Q hQ β a μ hobs P Pdag hP h⟩

/-- The covariance at large scales. -/
theorem covarianceScaling : CovarianceScalingStatement :=
  covarianceScaling_proved

/-! ## Local estimates -/

/-- The solution for the localized coefficients: values at points, their measurability, and the
distance to the evolved field. -/
theorem localizedSolution : LocalizedSolutionStatement :=
  localizedSolution_proved

/-- The local energy estimate. -/
theorem localEnergy : LocalEnergyStatement :=
  localEnergy_proved

/-- The distance of a field to its Gaussian averages. -/
theorem gaussianOscillation : GaussianOscillationStatement :=
  gaussianOscillation_proved

/-- Decay of the Gaussian averages of the weak fluxes. -/
theorem averagedFlux : AveragedFluxStatement :=
  averagedFlux_proved

/-! ## Mixing and regeneration -/

/-- Decay of the correlation of two local observations. -/
theorem localMixing : LocalMixingStatement :=
  localMixing_proved

/-- The regeneration times and their moments. -/
theorem regenerationStructure : RegenerationStructureStatement :=
  Dec19.regenerationStructure

/-- Factorization at a regeneration time. -/
theorem regenerationFactorization : RegenerationFactorizationStatement :=
  Dec19.regenerationFactorization

/-- The distribution of the regeneration times. -/
theorem renewal : RenewalStatement :=
  renewal_proved

/-! ## The optimal order -/

/-- An example in which the order of the first error term is optimal. -/
theorem sharpExample : SharpExampleStatement :=
  sharpExample_proved

/-! ## Three computations for the leading fields -/

/-- The `L¹` norms of the derivatives of the test functions grow at most like a Gaussian in the
rescaled force. -/
theorem leadingTestFunctionBound : LeadingTestFunctionBoundStatement :=
  Dec19.leadingTestFunctionBound

/-- The rescaling of the leading fields. -/
theorem leadingFieldRescaling : LeadingFieldRescalingStatement :=
  Dec19.leadingFieldRescaling

/-- The form of the profiles. -/
theorem leadingProfileForm : LeadingProfileFormStatement :=
  Dec19.leadingProfileForm

end EinsteinFull.Dec19.Closing
