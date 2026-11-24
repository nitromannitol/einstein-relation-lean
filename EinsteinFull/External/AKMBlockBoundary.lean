import EinsteinFull.External.Draft.AKMBlockEstimates
import EinsteinFull.Homogenization.AKMFrozenBlockBridge
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved

/-!
# Armstrong, Kuusi and Mourrat, Lemma 5.29 (ii)

The boundary-layer bound of the centered localized block energy, proved from the formalization
of the book.
-/

namespace EinsteinFull.External

/-- Armstrong–Kuusi–Mourrat, Lemma 5.29 (ii), (5.91)-(5.92), for the localization selected from
(5.85). It follows from the frozen statement `QSH.Frozen.blockBoundary` of the book library, proved
there as `QSH.blockBoundary_holds` for every localization satisfying (5.85), through
`EinsteinFull.QSHBridge.akmBlockBoundaryStmt_of_blockBoundary`. Physical, matrix and clock
applications remain internal. -/
theorem akm_block_boundary : EinsteinFull.External.Draft.akmBlockBoundaryStmt :=
  EinsteinFull.QSHBridge.akmBlockBoundaryStmt_of_blockBoundary QSH.blockBoundary_holds

end EinsteinFull.External
