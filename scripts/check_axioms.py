#!/usr/bin/env python3
"""Require one axiom report for each of the twenty-one numbered results, the regeneration, mixing and physical diffusion companions, every theorem of
EinsteinFull/Dec19/Closing.lean, localizedSolution_everywhere, the three theorems for laws invariant under reflection and the two on polynomial approximation in odd dimension, listing the three standard axioms and otherwise only the literature inputs of the README. Usage: check_axioms.py <log of EinsteinFullAudit/Axioms.lean>"""
import pathlib
import re
import sys

expected = {
    'EinsteinFull.Frozen.uniform_small_force_expansion', 'EinsteinFull.Frozen.mobility_rate',
    'EinsteinFull.Frozen.response', 'EinsteinFull.Frozen.environmental_factorization',
    'EinsteinFull.Frozen.uniform_lattice_renewal', 'EinsteinFull.Proofs.uniform_lattice_renewal_with_summability',
    'EinsteinFull.Frozen.local_mixing',
    'EinsteinFull.Frozen.correlation_tail', 'EinsteinFull.Frozen.gauge', 'EinsteinFull.Frozen.forced_scalar_decay',
    'EinsteinFull.Frozen.forced_local_estimates', 'EinsteinFull.Frozen.forced_weak_flux',
    'EinsteinFull.Frozen.covariance_scaling', 'EinsteinFull.Frozen.forced_comparison',
    'EinsteinFull.Frozen.late_force_replacement', 'EinsteinFull.Frozen.finite_time_unforced_commutator',
    'EinsteinFull.Frozen.late_homogeneous_propagation', 'EinsteinFull.Frozen.endpoint_comparison',
    'EinsteinFull.Frozen.correlation_profile', 'EinsteinFull.Frozen.kernel_integration',
    'EinsteinFull.Frozen.sharp_example', 'EinsteinFull.Frozen.regeneration_factorization',
    'EinsteinFull.Regeneration.uniform_source_minorization_reduced',
    'EinsteinFull.Regeneration.regeneration_tails_reduced',
    'EinsteinFull.Regeneration.full_range_reduced_coupling_nonreturn',
    'EinsteinFull.Proofs.RegenerationFactorizationAt',
    'EinsteinFull.Proofs.regeneration_factorization_of_environmentLaw',
    'EinsteinFull.Proofs.exists_reduced_regeneration_factorization_of_environmentLaw',
    'EinsteinFull.Proofs.environmental_factorization_of_environmentLaw',
    'EinsteinFull.Proofs.regeneration_moments_of_environmentLaw',
    'EinsteinFull.Proofs.uniform_lattice_renewal_estimate_of_environmentLaw',
    'EinsteinFull.Proofs.uniform_lattice_renewal_of_environmentLaw',
    'EinsteinFull.Proofs.delayed_renewal_of_environmentLaw',
    'EinsteinFull.Proofs.fixed_radius_mixing_of_environmentLaw',
    'EinsteinFull.Proofs.phase_error_of_environmentLaw',
    'EinsteinFull.Proofs.reduced_coupling_action_of_environmentLaw',
    'EinsteinFull.Proofs.cycle_decomposition_of_environmentLaw',
    'EinsteinFull.Proofs.local_mixing_of_environmentLaw',
    'EinsteinFull.Proofs.forced_evolution_local_mixing_of_environmentLaw',
    'EinsteinFull.Proofs.exists_signed_physical_family',
    'EinsteinFull.Proofs.hasDiffusivity_unforced_physical',
    'EinsteinFull.Proofs.exists_signed_physical_velocity_family',
    'EinsteinFull.Proofs.exists_physical_einstein_family',
    # The results of the revised version.
    'EinsteinFull.Dec19.Closing.velocityExpansion', 'EinsteinFull.Dec19.Closing.mobilityRate',
    'EinsteinFull.Dec19.Closing.pathFormula', 'EinsteinFull.Dec19.Closing.correlationRepresentation',
    'EinsteinFull.Dec19.Closing.correlationProfile', 'EinsteinFull.Dec19.Closing.correlationTail',
    'EinsteinFull.Dec19.Closing.correlationIntegralExpansion',
    'EinsteinFull.Dec19.Closing.evolvedFieldAnalytic', 'EinsteinFull.Dec19.Closing.smoothedFieldDecay',
    'EinsteinFull.Dec19.Closing.smoothedFluxDecay', 'EinsteinFull.Dec19.Closing.fieldComparison',
    'EinsteinFull.Dec19.Closing.smoothedFluxDecay_and_fieldComparison',
    'EinsteinFull.Dec19.Closing.covarianceScaling', 'EinsteinFull.Dec19.Closing.localizedSolution',
    'EinsteinFull.Dec19.Closing.localEnergy', 'EinsteinFull.Dec19.Closing.gaussianOscillation',
    'EinsteinFull.Dec19.Closing.averagedFlux', 'EinsteinFull.Dec19.Closing.localMixing',
    'EinsteinFull.Dec19.Closing.regenerationStructure',
    'EinsteinFull.Dec19.Closing.regenerationFactorization', 'EinsteinFull.Dec19.Closing.renewal',
    'EinsteinFull.Dec19.Closing.sharpExample', 'EinsteinFull.Dec19.Closing.leadingTestFunctionBound',
    'EinsteinFull.Dec19.Closing.leadingFieldRescaling', 'EinsteinFull.Dec19.Closing.leadingProfileForm',
    'EinsteinFull.Dec19.localizedSolution_everywhere', 'EinsteinFull.Dec19.velocityOdd',
    'EinsteinFull.Dec19.reflectionExpansion', 'EinsteinFull.Dec19.reflectionMobilityRate',
    'EinsteinFull.Dec19.no_taylorExpansion_of_odd_criticalTerm', 'EinsteinFull.Dec19.velocity_no_taylorExpansion',
}
standard = {'propext', 'Classical.choice', 'Quot.sound'}
# The literature inputs of the README, each stated in EinsteinFull/External/; the comparator
# runner reads the same list.
root = pathlib.Path(__file__).resolve().parents[1]
literature = {'EinsteinFull.External.' + n for n in (root / 'scripts/literature_inputs.txt').read_text().split()}
log = pathlib.Path(sys.argv[1]).read_text()
if re.search(r'warning:|sorryAx|declaration uses .sorry', log, re.IGNORECASE):
    raise SystemExit('Axiom audit emitted a warning or reported sorryAx')
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.S)
seen, used = set(), set()
for theorem, axioms in reports:
    if theorem not in expected or theorem in seen:
        raise SystemExit('Unexpected or duplicate axiom report: ' + theorem)
    actual = {a.strip() for a in axioms.split(',')}
    permitted = standard | literature if theorem.startswith('EinsteinFull.Frozen.') else standard
    if not standard <= actual or not actual <= permitted:
        raise SystemExit('Unexpected axioms for ' + theorem + ': ' + ', '.join(sorted(actual - permitted)))
    seen.add(theorem); used |= actual - standard
if seen != expected:
    raise SystemExit('Missing axiom reports: ' + ', '.join(sorted(expected - seen)))
print(f'All {len(expected)} audited results use exactly propext, Classical.choice, Quot.sound and literature '
      f'inputs ({len(used)} of the {len(literature)} listed).')
