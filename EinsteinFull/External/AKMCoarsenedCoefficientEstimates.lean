import EinsteinFull.External.Draft.AKMCoarsenedCoefficientEstimates
import EinsteinFull.Homogenization.AKMFrozenBridge
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved

/-!
# Armstrong, Kuusi and Mourrat, Lemma 5.24

The bounds (5.63)-(5.64) of the coarsened coefficient and of the normalized flux defect at
`s = 1`, proved from the formalization of the book.
-/

namespace EinsteinFull.External

/-- Armstrong–Kuusi–Mourrat, Definition 5.23 and Lemma 5.24, (5.63)–(5.64), printed p. 216, with
`s = 1`, for almost surely measurable random variables (Remark 5.17). It is the frozen statement
`QSH.Frozen.coarsenedCoefficientEstimates` of the book library, proved there as
`QSH.coarsenedCoefficientEstimates_holds`, transported by
`EinsteinFull.QSHBridge.akmCoarsenedCoefficientEstimatesStmt_of_coarsenedCoefficientEstimates`.
Complex-force, stationary and horizontal transfers remain internal. -/
theorem akm_coarsened_coefficient_estimates :
    EinsteinFull.External.Draft.akmCoarsenedCoefficientEstimatesStmt :=
  EinsteinFull.QSHBridge.akmCoarsenedCoefficientEstimatesStmt_of_coarsenedCoefficientEstimates
    QSH.coarsenedCoefficientEstimates_holds

end EinsteinFull.External
