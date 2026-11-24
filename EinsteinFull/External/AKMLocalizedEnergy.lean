import EinsteinFull.External.Draft.AKMLocalizedEnergy
import EinsteinFull.Homogenization.AKMFrozenBridge
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved

namespace EinsteinFull.External

/-- Armstrong–Kuusi–Mourrat, (5.85), pp. 221–222, with the finite-domain coordinate minimizers of
pp. 155–156 and the variational energy (4.103), for `r ≥ 2`, with the localization error bounded
as an almost surely measurable random variable (Remark 5.17). It is the frozen statement
`QSH.Frozen.localizedEnergy` of the book library, proved there as `QSH.localizedEnergy_holds`,
transported by `EinsteinFull.QSHBridge.akmLocalizedEnergyStmt_of_localizedEnergy`.
Stationary, horizontal and joint-clock applications remain internal. -/
theorem akm_localized_energy : EinsteinFull.External.Draft.akmLocalizedEnergyStmt :=
  EinsteinFull.QSHBridge.akmLocalizedEnergyStmt_of_localizedEnergy QSH.localizedEnergy_holds

end EinsteinFull.External
