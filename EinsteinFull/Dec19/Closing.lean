import EinsteinFull.Dec19.Root
import EinsteinFull.Dec19.CorrelationRepresentationProof
import EinsteinFull.Dec19.VelocityFamilyCorollary

/-!
# The main theorem

The expansion of the velocity follows from the representation of the velocity and of the clock rate
by the correlation kernels and from the expansion of the time integrals of the kernels. The latter
follows from the profile and the tail of the kernels, which appear here as hypotheses.
-/

open MeasureTheory
open scoped Topology NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The expansion of the velocity, from the profile and the tail of the correlation kernels. -/
theorem velocityExpansion_of_profile_tail (hprofile : CorrelationProfileStatement)
    (htail : CorrelationTailStatement) : VelocityExpansionStatement :=
  velocityExpansion_of_representation_integral correlationRepresentation_proved
    (correlationIntegralExpansion_of_profile_tail hprofile htail)

/-- The first-order rate, from the profile and the tail of the correlation kernels. -/
theorem mobilityRate_of_profile_tail (hprofile : CorrelationProfileStatement)
    (htail : CorrelationTailStatement) : MobilityRateStatement :=
  mobilityRate_of_velocityExpansion (velocityExpansion_of_profile_tail hprofile htail)

/-- The expansion of the velocity on an existing family of diffusions, with its diffusivity and its
velocities, from the profile and the tail of the correlation kernels. -/
theorem velocityFamily_expansion_of_profile_tail (hprofile : CorrelationProfileStatement)
    (htail : CorrelationTailStatement) (d : ℕ) (hd : 2 ≤ d) (D : StructuralData d) :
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
  exists_velocityFamily_expansion (velocityExpansion_of_profile_tail hprofile htail) d hd D

#print axioms velocityExpansion_of_profile_tail
#print axioms mobilityRate_of_profile_tail
#print axioms velocityFamily_expansion_of_profile_tail

end EinsteinFull.Dec19
