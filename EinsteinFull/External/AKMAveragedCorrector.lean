import EinsteinFull.External.Draft.AKMAveragedCorrector
import EinsteinFull.Homogenization.AKMFrozenBridge
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved

/-!
# Armstrong, Kuusi and Mourrat, Theorem 4.1, (4.2)

The Gaussian average of the corrector gradient at `s = 1`, proved from the formalization of the
book.
-/

namespace EinsteinFull.External

/-- Armstrong–Kuusi–Mourrat, Theorem 4.1, (4.2), printed p. 124, with `s = 1`: the Gaussian
average of the corrector gradient. It is the frozen statement
`QSH.Frozen.averagedCorrectorGradient` of the book library, proved there as
`QSH.averagedCorrectorGradient_holds`, transported by
`EinsteinFull.QSHBridge.akmAveragedCorrectorStmt_of_averagedCorrectorGradient`. Complex-force,
stationary and horizontal transfers remain internal. -/
theorem akm_averaged_corrector : EinsteinFull.External.Draft.akmAveragedCorrectorStmt :=
  EinsteinFull.QSHBridge.akmAveragedCorrectorStmt_of_averagedCorrectorGradient
    QSH.averagedCorrectorGradient_holds

end EinsteinFull.External
