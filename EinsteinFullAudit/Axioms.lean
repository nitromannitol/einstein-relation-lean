import EinsteinFull
import EinsteinFull.Dec19.Closing
import EinsteinFull.Dec19.LocalizedSolutionEverywhere
import EinsteinFull.Dec19.NoTaylorExpansion
import EinsteinFull.Dec19.ReflectionSymmetry

/-! The axiom report of every numbered result and the regeneration, mixing and physical diffusion companions, of every theorem of `EinsteinFull.Dec19.Closing`, of `EinsteinFull.Dec19.localizedSolution_everywhere`, of the three theorems for laws invariant under reflection, and of the two theorems on polynomial approximation in odd dimension; `scripts/check_axioms.py` checks it. -/

#print axioms EinsteinFull.Frozen.uniform_small_force_expansion
#print axioms EinsteinFull.Frozen.mobility_rate
#print axioms EinsteinFull.Frozen.response
#print axioms EinsteinFull.Frozen.environmental_factorization
#print axioms EinsteinFull.Frozen.uniform_lattice_renewal
#print axioms EinsteinFull.Proofs.uniform_lattice_renewal_with_summability
#print axioms EinsteinFull.Frozen.local_mixing
#print axioms EinsteinFull.Frozen.correlation_tail
#print axioms EinsteinFull.Frozen.gauge
#print axioms EinsteinFull.Frozen.forced_scalar_decay
#print axioms EinsteinFull.Frozen.forced_local_estimates
#print axioms EinsteinFull.Frozen.forced_weak_flux
#print axioms EinsteinFull.Frozen.covariance_scaling
#print axioms EinsteinFull.Frozen.forced_comparison
#print axioms EinsteinFull.Frozen.late_force_replacement
#print axioms EinsteinFull.Frozen.finite_time_unforced_commutator
#print axioms EinsteinFull.Frozen.late_homogeneous_propagation
#print axioms EinsteinFull.Frozen.endpoint_comparison
#print axioms EinsteinFull.Frozen.correlation_profile
#print axioms EinsteinFull.Frozen.kernel_integration
#print axioms EinsteinFull.Frozen.sharp_example
#print axioms EinsteinFull.Frozen.regeneration_factorization

#print axioms EinsteinFull.Regeneration.uniform_source_minorization_reduced
#print axioms EinsteinFull.Regeneration.regeneration_tails_reduced
#print axioms EinsteinFull.Regeneration.full_range_reduced_coupling_nonreturn
#print axioms EinsteinFull.Proofs.RegenerationFactorizationAt
#print axioms EinsteinFull.Proofs.regeneration_factorization_of_environmentLaw
#print axioms EinsteinFull.Proofs.exists_reduced_regeneration_factorization_of_environmentLaw
#print axioms EinsteinFull.Proofs.environmental_factorization_of_environmentLaw
#print axioms EinsteinFull.Proofs.regeneration_moments_of_environmentLaw
#print axioms EinsteinFull.Proofs.uniform_lattice_renewal_estimate_of_environmentLaw
#print axioms EinsteinFull.Proofs.uniform_lattice_renewal_of_environmentLaw
#print axioms EinsteinFull.Proofs.delayed_renewal_of_environmentLaw
#print axioms EinsteinFull.Proofs.fixed_radius_mixing_of_environmentLaw
#print axioms EinsteinFull.Proofs.phase_error_of_environmentLaw
#print axioms EinsteinFull.Proofs.reduced_coupling_action_of_environmentLaw
#print axioms EinsteinFull.Proofs.cycle_decomposition_of_environmentLaw
#print axioms EinsteinFull.Proofs.local_mixing_of_environmentLaw
#print axioms EinsteinFull.Proofs.forced_evolution_local_mixing_of_environmentLaw
#print axioms EinsteinFull.Proofs.exists_signed_physical_family
#print axioms EinsteinFull.Proofs.hasDiffusivity_unforced_physical
#print axioms EinsteinFull.Proofs.exists_signed_physical_velocity_family
#print axioms EinsteinFull.Proofs.exists_physical_einstein_family

/-! The results of the revised version. -/

#print axioms EinsteinFull.Dec19.Closing.velocityExpansion
#print axioms EinsteinFull.Dec19.Closing.mobilityRate
#print axioms EinsteinFull.Dec19.Closing.pathFormula
#print axioms EinsteinFull.Dec19.Closing.correlationRepresentation
#print axioms EinsteinFull.Dec19.Closing.correlationProfile
#print axioms EinsteinFull.Dec19.Closing.correlationTail
#print axioms EinsteinFull.Dec19.Closing.correlationIntegralExpansion
#print axioms EinsteinFull.Dec19.Closing.evolvedFieldAnalytic
#print axioms EinsteinFull.Dec19.Closing.smoothedFieldDecay
#print axioms EinsteinFull.Dec19.Closing.smoothedFluxDecay
#print axioms EinsteinFull.Dec19.Closing.fieldComparison
#print axioms EinsteinFull.Dec19.Closing.smoothedFluxDecay_and_fieldComparison
#print axioms EinsteinFull.Dec19.Closing.covarianceScaling
#print axioms EinsteinFull.Dec19.Closing.localizedSolution
#print axioms EinsteinFull.Dec19.Closing.localEnergy
#print axioms EinsteinFull.Dec19.Closing.gaussianOscillation
#print axioms EinsteinFull.Dec19.Closing.averagedFlux
#print axioms EinsteinFull.Dec19.Closing.localMixing
#print axioms EinsteinFull.Dec19.Closing.regenerationStructure
#print axioms EinsteinFull.Dec19.Closing.regenerationFactorization
#print axioms EinsteinFull.Dec19.Closing.renewal
#print axioms EinsteinFull.Dec19.Closing.sharpExample
#print axioms EinsteinFull.Dec19.Closing.leadingTestFunctionBound
#print axioms EinsteinFull.Dec19.Closing.leadingFieldRescaling
#print axioms EinsteinFull.Dec19.Closing.leadingProfileForm
#print axioms EinsteinFull.Dec19.localizedSolution_everywhere
#print axioms EinsteinFull.Dec19.velocityOdd
#print axioms EinsteinFull.Dec19.reflectionExpansion
#print axioms EinsteinFull.Dec19.reflectionMobilityRate
#print axioms EinsteinFull.Dec19.no_taylorExpansion_of_odd_criticalTerm
#print axioms EinsteinFull.Dec19.velocity_no_taylorExpansion
