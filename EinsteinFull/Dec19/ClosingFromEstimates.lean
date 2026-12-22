import EinsteinFull.Dec19.ClosingFromProfileTail
import EinsteinFull.Dec19.CorrelationProfileFromFields
import EinsteinFull.Dec19.CorrelationTailFromLocalMixing
import EinsteinFull.Dec19.LocalMixingProof
import EinsteinFull.Dec19.SmoothedFieldDecayProof
import EinsteinFull.Dec19.LeadingFields
import EinsteinFull.Dec19.CovarianceScalingProved

/-!
# The main theorem from two estimates

The whole chain, with only the comparison of the evolved fields with their approximation and the
localized solution as hypotheses.
-/

open MeasureTheory
open scoped Topology NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The profile of the correlation kernels, from the comparison of the fields. -/
theorem correlationProfile_of_estimates (hcompare : FieldComparisonStatement) :
    CorrelationProfileStatement :=
  correlationProfile_of_fields smoothedFieldDecay smoothedFluxDecay_proved hcompare
    covarianceScaling_proved leadingTestFunctionBound leadingFieldRescaling leadingProfileForm

/-- The tail of the correlation kernels, from the localized solution. -/
theorem correlationTail_of_estimates (hlocal : LocalizedSolutionStatement) :
    CorrelationTailStatement :=
  correlationTail_of_localMixing smoothedFieldDecay hlocal localMixing_proved

/-- The expansion of the time integrals of the kernels, from the two estimates. -/
theorem correlationIntegralExpansion_of_estimates (hcompare : FieldComparisonStatement)
    (hlocal : LocalizedSolutionStatement) :
    CorrelationIntegralExpansionStatement :=
  correlationIntegralExpansion_of_profile_tail (correlationProfile_of_estimates hcompare)
    (correlationTail_of_estimates hlocal)

/-- The expansion of the velocity, from the two estimates. -/
theorem velocityExpansion_of_estimates (hcompare : FieldComparisonStatement)
    (hlocal : LocalizedSolutionStatement) :
    VelocityExpansionStatement :=
  velocityExpansion_of_profile_tail (correlationProfile_of_estimates hcompare)
    (correlationTail_of_estimates hlocal)

/-- The first-order rate, from the two estimates. -/
theorem mobilityRate_of_estimates (hcompare : FieldComparisonStatement)
    (hlocal : LocalizedSolutionStatement) :
    MobilityRateStatement :=
  mobilityRate_of_profile_tail (correlationProfile_of_estimates hcompare)
    (correlationTail_of_estimates hlocal)

/-- The expansion of the velocity on an existing family of diffusions, with its diffusivity and its
velocities, from the two estimates. -/
theorem velocityFamily_expansion_of_estimates (hcompare : FieldComparisonStatement)
    (hlocal : LocalizedSolutionStatement)
    (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
    ∃ (C lamStar : ℝ), 0 < C ∧ 0 < lamStar ∧ ∃ hstar : lamStar ≤ Real.exp (-1),
    ∀ Q : EnvironmentLaw d D.ellipticity D.dependenceRange, HasSmoothBounds D Q →
    ∃ (b : Fin (d + 1) → Vec d) (c : Vec d),
      (∑ j, euclideanNorm (b j)) + euclideanNorm c ≤ C ∧
      ∃ (P : DiffusionFamily d) (velocity : ℝ → Vec d),
        let covariance := (∫ ω, ω.2 0 ∂reducedLaw Q)⁻¹ • homogenizedCoefficient Q
        IsSignedPhysicalFamily (firstDir hd) Q P ∧
        HasDiffusivity Q.measure (originLaw (P 0)) covariance ∧
        velocity 0 = 0 ∧
        (∀ lam ≠ 0, HasQuenchedVelocity Q.measure (originLaw (P lam)) (velocity lam)) ∧
        b 0 = covariance.mulVec (unitVector (firstDir hd)) ∧
        ∀ (lam : ℝ) (hlam : 0 < |lam|) (hsmall : |lam| ≤ lamStar),
          euclideanNorm (velocity lam - (∑ j : Fin (d + 1), lam ^ (j.val + 1) • b j) -
              criticalVelocityTerm d lam (abs_pos.mp hlam) • c) ≤
            C * |lam| ^ (d + 1) * expansionModulus |lam| hlam (hsmall.trans hstar) :=
  velocityFamily_expansion_of_profile_tail (correlationProfile_of_estimates hcompare)
    (correlationTail_of_estimates hlocal) d hd D

end EinsteinFull.Dec19
