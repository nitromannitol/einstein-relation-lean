import EinsteinFull.Dec19.Statements
import EinsteinFull.Proofs.PhysicalFamily
import EinsteinFull.Proofs.PhysicalTransport

/-!
# The expansion of the velocity on an existing family of diffusions

The expansion of the velocity is a statement about every signed family of diffusions, every
diffusivity of its unforced member and every choice of its velocities. Such a family, its
diffusivity and its velocities exist, so the expansion holds for concrete objects.
-/

open MeasureTheory
open scoped Topology NNReal ENNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- From the expansion of the velocity: for every law in the smooth class there are a signed family
of diffusions, the diffusivity of its unforced member and the velocities of its forced members, and
the velocity has the expansion in powers of the force. -/
theorem exists_velocityFamily_expansion (h : VelocityExpansionStatement)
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
            C * |lam| ^ (d + 1) * expansionModulus |lam| hlam (hsmall.trans hstar) := by
  obtain ⟨C, lamStar, hC, hlamStar, hstar, hexp⟩ := h d hd D
  refine ⟨C, lamStar, hC, hlamStar, hstar, fun Q hQ => ?_⟩
  obtain ⟨b, c, hsize, hb⟩ := hexp Q hQ
  obtain ⟨P, hP⟩ := Proofs.exists_signed_physical_family hd D Q hQ
  have hdiff := Proofs.hasDiffusivity_unforced_physical d hd D Q hQ P hP
  obtain ⟨velocity, hzero, hvelocity⟩ :=
    Proofs.exists_signed_physical_velocity_family hd D Q hQ P hP
  obtain ⟨hfirst, hbound⟩ := hb P hP _ hdiff
  exact ⟨b, c, hsize, P, velocity, hP, hdiff, hzero, hvelocity, hfirst,
    hbound velocity hvelocity⟩

#print axioms exists_velocityFamily_expansion

end EinsteinFull.Dec19
