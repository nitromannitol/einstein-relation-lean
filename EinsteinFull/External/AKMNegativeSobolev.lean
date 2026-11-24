import EinsteinFull.External.Draft.AKMNegativeSobolev
import EinsteinFull.Homogenization.AKMFrozenBridge
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved

/-!
# Armstrong, Kuusi and Mourrat, Theorem 4.24, (4.126)

The negative Sobolev norms of the rescaled corrector gradient and of the centered flux at
`s = 1`, proved from the formalization of the book.
-/

namespace EinsteinFull.External

/-- Armstrong–Kuusi–Mourrat, (4.126) after Theorem 4.24, printed p. 173, for integer orders
strictly above `d/2`, with `s = 1`. It is the frozen statement
`QSH.Frozen.negativeSobolevCorrector` of the book library, proved there as
`QSH.negativeSobolevCorrector_holds`, transported by
`EinsteinFull.QSHBridge.akmNegativeSobolevStmt_of_negativeSobolevCorrector`. Horizontal, physical
and Schwartz-test transfers remain internal. -/
theorem akm_negative_sobolev : EinsteinFull.External.Draft.akmNegativeSobolevStmt :=
  EinsteinFull.QSHBridge.akmNegativeSobolevStmt_of_negativeSobolevCorrector
    QSH.negativeSobolevCorrector_holds

end EinsteinFull.External
