import EinsteinFull.Dec19.ClosingFromEstimates
import EinsteinFull.Dec19.FieldComparisonProof
import EinsteinFull.Dec19.LocalizedSolutionProof

/-!
# The expansion of the velocity from the correlation kernels

The comparison of the evolved fields gives the profile of the correlation kernels, and the localized
solution gives their tail. With these two the time integrals of the kernels, the velocity and the
first-order rate follow. No statement is assumed here.
-/

open MeasureTheory

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The profile of the correlation kernels. -/
theorem correlationProfile_by_comparison : CorrelationProfileStatement :=
  correlationProfile_of_estimates fieldComparison_proved

/-- The tail of the correlation kernels. -/
theorem correlationTail_proved : CorrelationTailStatement :=
  correlationTail_of_estimates localizedSolution_proved

/-- The expansion of the time integrals of the correlation kernels. -/
theorem correlationIntegralExpansion_by_comparison : CorrelationIntegralExpansionStatement :=
  correlationIntegralExpansion_of_estimates fieldComparison_proved localizedSolution_proved

/-- The expansion of the velocity in powers of the force. -/
theorem velocityExpansion_by_kernels : VelocityExpansionStatement :=
  velocityExpansion_of_estimates fieldComparison_proved localizedSolution_proved

/-- The velocity divided by the force differs from the diffusivity in the direction of the force by
at most a constant times the force. -/
theorem mobilityRate_by_kernels : MobilityRateStatement :=
  mobilityRate_of_estimates fieldComparison_proved localizedSolution_proved

/-- The expansion of the velocity on an existing family of diffusions, with its diffusivity and its
velocities. -/
theorem velocityFamily_expansion_by_kernels (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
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
  velocityFamily_expansion_of_estimates fieldComparison_proved localizedSolution_proved d hd D

end EinsteinFull.Dec19
