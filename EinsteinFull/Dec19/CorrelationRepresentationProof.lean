import EinsteinFull.Dec19.Statements
import EinsteinFull.Closures.RootClosures
import EinsteinFull.Frozen.Response

/-!
# The velocity and the clock rate as limits of damped integrals of the correlation kernels

The existence of the velocity and of the clock rate at nonzero force and the two formulas are
already proved; here they are put together.
-/

open MeasureTheory Filter
open scoped Topology NNReal

namespace EinsteinFull.Dec19

open EinsteinRelation

/-- For real nonzero force the reduced diffusion has a velocity and its clock has a rate, and both
are given by the damped time integrals of the correlation kernels. -/
theorem correlationRepresentation_proved : CorrelationRepresentationStatement := by
  intro d hd D Q hQ β a μ hobs P hP lam hlam Y hY
  obtain ⟨⟨PX, PY, hPX, hPY⟩, hunique⟩ :=
    Blueprint.clr_cl_node_eq_u2E_reduced_u2D_generator_u23_pathwise d hd D Q hQ (firstDir hd) lam
  have hcoupled : ∀ᵐ ω ∂Q.measure, ∃ hω : IsRegular D.ellipticity ω,
      PX (0, ω) = (Y (0, ω)).map
        (fun γ => Clock.InverseMeaningV3.inverseClockPath ω γ D.ellipticity hω) := by
    filter_upwards [hunique PX Y hPX hY, Q.regular] with ω h hreg
    exact ⟨hreg, (h hreg).1⟩
  obtain ⟨Λ, -, hclock⟩ :=
    Blueprint.clr_cl_node_eq_u2E_time_u2D_change_u2D_identities_u23_forced_u2D_clock
      D.ellipticity D.one_le_ellipticity
  obtain ⟨η, -, vY, -, -, hrate, -, hvelocity, -⟩ :=
    hclock d hd D.dependenceRange D.derivativeBound Q D.one_le_dependenceRange
      D.derivativeBound_pos hQ lam hlam PX Y hPX hY hcoupled
  refine ⟨⟨vY, hvelocity⟩, ⟨η, hrate⟩, fun velocity hv η' hη => ?_⟩
  obtain ⟨k, j, hk, hj, hvel, hclockRate, -⟩ :=
    (Frozen.response d hd D Q hQ β a μ hobs.drift hobs.coefficient hobs.clock lam (P lam)
      (hP lam)).2 hlam Y hY velocity hv η' hη
  exact ⟨k, j, hk, hj, hvel, hclockRate⟩

#print axioms correlationRepresentation_proved

end EinsteinFull.Dec19
