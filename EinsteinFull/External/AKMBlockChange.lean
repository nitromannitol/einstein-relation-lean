import EinsteinFull.External.Draft.AKMBlockEstimates
import EinsteinFull.Homogenization.AKMFrozenBlockBridge
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved

/-!
# Armstrong, Kuusi and Mourrat, Lemma 5.29 (iii)

The change of the smoothing scale of the centered localized block energy, proved from the
formalization of the book.
-/

namespace EinsteinFull.External

/-- Armstrong–Kuusi–Mourrat, Lemma 5.29 (iii), for the localization selected from (5.85). It follows
from the frozen statement `QSH.Frozen.blockChange` of the book library, proved there as
`QSH.blockChange_holds` for every localization satisfying (5.85), through
`EinsteinFull.QSHBridge.akmBlockChangeStmt_of_blockChange`. Physical, matrix and clock applications
remain internal. -/
theorem akm_block_change : EinsteinFull.External.Draft.akmBlockChangeStmt :=
  EinsteinFull.QSHBridge.akmBlockChangeStmt_of_blockChange QSH.blockChange_holds

end EinsteinFull.External
