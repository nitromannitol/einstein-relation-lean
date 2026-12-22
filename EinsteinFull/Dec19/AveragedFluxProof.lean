import EinsteinFull.Dec19.AveragedFluxAssembly
import EinsteinFull.Dec19.AveragedFluxCrudeBound
import EinsteinFull.Dec19.FluxSmallScale

/-!
# Decay of the Gaussian averages of the weak fluxes

The bound of `AveragedFluxStatement`, from the bound for all times with a polynomial factor and the
bound at scales below the diffusive scale.
-/

namespace EinsteinFull.Dec19

/-- The Gaussian averages of the weak fluxes of the evolved fields decay faster than the inverse of
the time. -/
theorem averagedFlux_proved : AveragedFluxStatement :=
  averagedFlux_of_bounds fluxAverage_crude_bound exists_eLpNorm_flux_average_le_of_small_scale

end EinsteinFull.Dec19
