import EinsteinFull.Proofs.LipschitzRegenerationMoments
import EinsteinFull.Blueprint.G1.Proofs.S3MRenewal
import EinsteinFull.Blueprint.G1.Proofs.SbxS4FixedRadius
import EinsteinFull.Blueprint.G1.Proofs.SbxS9PhaseError
import EinsteinFull.Blueprint.Roots.Proofs.W4Queue0345_2
import EinsteinFull.Calculus.CLKMCouplingAction
import EinsteinFull.Calculus.SbxAGMPActionAssemblerR07

/-! Growing-support covariance mixing under the standing environment law. -/

namespace EinsteinFull.Proofs

open EinsteinFull.Blueprint

/-- The delayed renewal identity for observations on the support radius. -/
theorem delayed_renewal_of_environmentLaw : node_rt_u3A_m_u2D_renewalStmt :=
  node_rt_u3A_m_u2D_renewal_of_deps environmental_factorization_of_environmentLaw
    cls3_cl_node_rt_u3A_global_u2D_geometry

/-- The fixed-radius estimates used in the local mixing proof. -/
theorem fixed_radius_mixing_of_environmentLaw :
    node_rt_u3A_local_u2D_mixing_u23_fixed_u2D_radiusStmt :=
  node_rt_u3A_local_u2D_mixing_u23_fixed_u2D_radius_of_deps
    environmental_factorization_of_environmentLaw uniform_lattice_renewal_estimate_of_environmentLaw
    cls3_cl_node_rt_u3A_remainder_u2D_moment cls3_cl_node_app_u3A_regen_u2D_tails

/-- The delayed-cycle phase error with structural constants. -/
theorem phase_error_of_environmentLaw :
    node_rt_u3A_local_u2D_mixing_u23_phase_u2D_errorStmt :=
  node_rt_u3A_local_u2D_mixing_u23_phase_u2D_error_of_deps delayed_renewal_of_environmentLaw
    uniform_lattice_renewal_estimate_of_environmentLaw cls3_cl_node_rt_u3A_remainder_u2D_moment
    fixed_radius_mixing_of_environmentLaw

/-- A reduced split coupling under Assumption 1.1 with positive no-return
probability and the corresponding endpoint action of the forced evolution. -/
theorem reduced_coupling_action_of_environmentLaw : S3KMCouplingActionNonreturn := by
  apply s3KMCouplingActionNonreturn_of_gmpAction s8_gmp_reduced_kernel_action
  intro d hd Lambda range
  obtain ⟨L, hL, hsep, hcouple⟩ :=
    Regeneration.full_range_reduced_coupling_nonreturn d hd Lambda range
  refine ⟨L, hL, hsep, ?_⟩
  intro l hl
  obtain ⟨delta, hd₀, hd₁, hcouple⟩ := hcouple l hl
  refine ⟨delta, 1, hd₀, hd₁, one_pos, le_rfl, ?_⟩
  intro Q lam h₀ h₁ _
  exact hcouple Q lam h₀ h₁

/-- The signed covariance estimate and the cycle decomposition under the
standing environment law. -/
theorem cycle_decomposition_of_environmentLaw : node_rt_u3A_km_u2D_decompStmt :=
  s3_km_decomp_of_coupling_action reduced_coupling_action_of_environmentLaw
    cls3_cl_node_rt_u3A_k_u2D_factor phase_error_of_environmentLaw
    regeneration_moments_of_environmentLaw cls3_cl_node_rt_u3A_remainder_u2D_moment

/-- Proposition 3.3 (`rt:local-mixing`) under Assumption 1.1, with a decay rate
independent of the observation radius. -/
theorem local_mixing_of_environmentLaw : node_rt_u3A_local_u2D_mixingStmt :=
  node_rt_u3A_local_u2D_mixing_of_deps cycle_decomposition_of_environmentLaw

end EinsteinFull.Proofs
