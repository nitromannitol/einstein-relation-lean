import EinsteinFull.External.Draft.AKMBlockEstimates
import EinsteinFull.Homogenization.AKMFrozenBlockBridge
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved

/-!
# Armstrong, Kuusi and Mourrat, Lemma 5.29 (i)

The bound (5.90) of the centered localized quadratic block energy, proved from the formalization
of the book.
-/

namespace EinsteinFull.External

/-- Armstrong–Kuusi–Mourrat, Lemma 5.29 (i), (5.90), for the localization selected from (5.85). It
follows from the frozen statement `QSH.Frozen.blockCLT` of the book library, proved there as
`QSH.blockCLT_holds` for every localization satisfying (5.85), through
`EinsteinFull.QSHBridge.akmBlockCltStmt_of_blockCLT`. Physical, matrix and clock applications remain
internal. -/
theorem akm_block_clt : EinsteinFull.External.Draft.akmBlockCltStmt :=
  EinsteinFull.QSHBridge.akmBlockCltStmt_of_blockCLT QSH.blockCLT_holds

end EinsteinFull.External
