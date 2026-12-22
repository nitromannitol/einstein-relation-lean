import EinsteinFull.Dec19.Root
import EinsteinFull.Frozen.UniformSmallForceExpansion

/-!
# The expansion of the velocity and the first-order rate

Both follow from the uniform expansion that is already proved: the constant is enlarged by one so
that it is positive, and the first-order rate, for both signs of the force, follows from the
expansion.
-/

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- The expansion of the velocity holds, with a positive constant. -/
theorem velocityExpansion_proved : VelocityExpansionStatement := by
  intro d hd D
  obtain ⟨C, lamStar, hC, hls, hstar, h⟩ := Frozen.uniform_small_force_expansion d hd D
  refine ⟨C + 1, lamStar, by linarith, hls, hstar, ?_⟩
  intro Q hQ
  obtain ⟨b, c, hbc, h⟩ := h Q hQ
  refine ⟨b, c, hbc.trans (by linarith), ?_⟩
  intro P hP covariance hcovariance
  obtain ⟨hb0, h⟩ := h P hP covariance hcovariance
  refine ⟨hb0, ?_⟩
  intro velocity hvelocity lam hlam hsmall
  refine (h velocity hvelocity lam hlam hsmall).trans ?_
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ?_
  unfold expansionModulus
  positivity

/-- The first-order rate holds for both signs of the force. -/
theorem mobilityRate_proved : MobilityRateStatement :=
  mobilityRate_of_velocityExpansion velocityExpansion_proved

#print axioms velocityExpansion_proved
#print axioms mobilityRate_proved

end EinsteinFull.Dec19
