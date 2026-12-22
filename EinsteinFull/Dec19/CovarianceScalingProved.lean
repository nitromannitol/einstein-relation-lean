import EinsteinFull.Dec19.CovarianceScalingProof
import EinsteinFull.Dec19.SmoothedFluxDecayProof

/-!
# The scaling limit of the covariance of the joint observation

The decay of the Gaussian averages of the centered flux of the evolved fields is proved in
`SmoothedFluxDecayProof`, and the covariance statement follows from it.
-/

namespace EinsteinFull.Dec19

/-- The scaling limit of the covariance of the joint observation. -/
theorem covarianceScaling_proved : CovarianceScalingStatement :=
  covarianceScaling_of_smoothedFluxDecay smoothedFluxDecay_proved

end EinsteinFull.Dec19
