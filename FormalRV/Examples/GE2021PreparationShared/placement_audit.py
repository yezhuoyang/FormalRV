"""Audit the universal extraction boundary, actual loop sites, and independent VM controls.

The optional closure audit includes the preparation prefix, release, and complete
VMResources certificate for this standalone fragment, not the full GE2021 paper.
All reported Lean results must pass a fresh source-bound kernel import.
"""
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.system_resource_audit import ProofInputs, digest


def placed_control(text, data, workspace, records, epoch, count):
    """Keep the actual compiled helper; wrap it in a hand-calculable allocation/call loop."""
    assert epoch >= 36800 and data + 729 <= workspace and count > 0
    prefix = text.split('program[data:', 1)[0]
    finish = epoch + count * 365800
    prefix, replacements = re.subn(
        r'(spec program:\n)  resource \{[^\n]+\}',
        rf'\g<1>  resource {{ qubits_min: 729 total, qubits: 1457 total, '
        rf'runtime_min: {count * 351000} ns, runtime: {finish} ns }}', prefix)
    assert replacements == 1
    return prefix + f'''program[data: 0, ancilla: {workspace + count * 728}, c: 0, syndrome: {records + count * 728}]:
  for 0 <= prep < 92 every 400 ns:
    @0 ns request_ancilla count=8 - (8 - (729 - prep*8)) ancilla[{data} + prep*8:{data} + prep*8 + (8 - (8 - (729 - prep*8))) - 1]
  for 0 <= k < {count} every 365800 ns:
    @{epoch} ns call surfaceRoundLogicalAncilla({data}, {workspace} + k*728, {records} + k*728)
    @{epoch + 353800} ns syndrome[{records} + k*728:{records} + k*728 + 727] -> decode_syndrome rounds=1
  @{finish} ns release_ancilla count=729 ancilla[{data}:{data + 728}]
'''


def main(include_composition=False, include_closure=False, reuse_audit=None):
    audit_name = 'closure' if include_closure else ('composition' if include_composition else 'placement')
    (HERE / (audit_name.upper() + '_AUDIT.json')).write_text(json.dumps({
        'status': 'RUNNING', 'started_at': datetime.now(timezone.utc).isoformat(),
        'full_GE2021_resource_theorem': False}) + '\n', encoding='utf-8')
    include_composition = include_composition or include_closure
    started = time.monotonic()
    manifest = HERE / 'placement_proofs.json'
    inputs_file = HERE / 'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    composition_manifest = HERE / 'composition_proofs.json'
    if include_composition:
        logs.update(json.loads(composition_manifest.read_text(encoding='utf-8')))
    closure_manifest = HERE / 'closure_proofs.json'
    if include_closure:
        logs.update(json.loads(closure_manifest.read_text(encoding='utf-8')))
    proofs = ProofInputs(ROOT, json.loads(inputs_file.read_text(encoding='utf-8')), reuse_audit)
    for module, log in logs.items():
        proofs.checked(module, ROOT / log)
    checked_names = {name for names in proofs.modules.values() for name in names}
    required = {
        'FormalRV.Examples.GE2021PreparationShared.PlacementBoundary.certificate',
        'FormalRV.Examples.GE2021PreparationShared.PreparationLoop.call',
        'FormalRV.Examples.GE2021PreparationShared.PreparationLoop.three_round_decode',
        'FormalRV.Examples.GE2021PreparationShared.PreparationLoopMemory.actual_action',
        'FormalRV.Examples.GE2021PreparationShared.PreparationLoopMemory.actual_loop_peak',
        'FormalRV.Examples.GE2021PreparationShared.PreparationLoopMemory.large_loop_peak',
        'FormalRV.Examples.GE2021PreparationShared.PlacementResources.upper',
        'FormalRV.Examples.GE2021PreparationShared.PlacementResources.lower',
        'FormalRV.Examples.GE2021PreparationShared.PlacementResources.services'}
    if include_composition:
        required.update({
            'FormalRV.QParamSpecSys.PublicRecordIterations.iterations',
            'FormalRV.QParamSpecSys.PublicRecordIterations.closed_iterations',
            'FormalRV.Examples.GE2021PreparationShared.PreparationProtocolSource.source',
            'FormalRV.Examples.GE2021PreparationShared.PreparationProtocolSource.protocol',
            'FormalRV.Examples.GE2021PreparationShared.PreparationProtocolSource.ssa',
            'FormalRV.Examples.GE2021PreparationShared.PreparationServices.fixed_machine',
            'FormalRV.Examples.GE2021PreparationShared.PreparationServices.upper',
            'FormalRV.Examples.GE2021PreparationShared.PreparationBounds.lower',
            'FormalRV.Examples.GE2021PreparationShared.PreparationBounds.fixed_routing_lower',
            'FormalRV.Examples.GE2021PreparationShared.PreparationMemory.exact_actions',
            'FormalRV.Examples.GE2021PreparationShared.PreparationMemory.from_caller',
            'FormalRV.Examples.GE2021PreparationShared.PreparationMemory.certificate',
            'FormalRV.Examples.GE2021PreparationShared.PreparationAdmission.maintenance'})
    if include_closure:
        required.update({
            'FormalRV.Examples.GE2021PreparationShared.AllocationLoop.from_caller',
            'FormalRV.Examples.GE2021PreparationShared.AllocationLoop.bandwidth',
            'FormalRV.Examples.GE2021PreparationShared.EncoderLifetime.selected',
            'FormalRV.Examples.GE2021PreparationShared.EncoderExecution.memory_run',
            'FormalRV.Examples.GE2021PreparationShared.FinalRelease.released',
            'FormalRV.Examples.GE2021PreparationShared.WholeMemory.certificate',
            'FormalRV.Examples.GE2021PreparationShared.WholeMemory.returned',
            'FormalRV.Examples.GE2021PreparationShared.WholeServices.admitted',
            'FormalRV.Examples.GE2021PreparationShared.WholeProtocol.execution',
            'FormalRV.Examples.GE2021PreparationShared.WholeSource.fixed_lower',
            'FormalRV.Examples.GE2021PreparationShared.WholeLowerBounds.both',
            'FormalRV.Examples.GE2021PreparationShared.WholeWitness.completed',
            'FormalRV.QParamSpecSys.SourceServiceCompletion.completion',
            'FormalRV.QParamSpecSys.ClosedSourceRegistry.of_layout',
            'FormalRV.QParamSpecSys.SavedStorageRule.rule',
            'FormalRV.QParamSpecSys.ResourceAllocationHistory.bands',
            'FormalRV.Examples.GE2021PreparationShared.WholePhysical.lifetime',
            'FormalRV.Examples.GE2021PreparationShared.WholePhysical.peak',
            'FormalRV.Examples.GE2021PreparationShared.WholePhysical.returned',
            'FormalRV.Examples.GE2021PreparationShared.WholePhysical.prefix_bound',
            'FormalRV.Examples.GE2021PreparationShared.WholeAllocations.actual_history',
            'FormalRV.Examples.GE2021PreparationShared.WholeAllocations.checked',
            'FormalRV.Examples.GE2021PreparationShared.WholeOwnership.certificate',
            'FormalRV.Examples.GE2021PreparationShared.WholeOwnership.quantum_exclusion',
            'FormalRV.Examples.GE2021PreparationShared.WholeSourceCertificate.obligations',
            'FormalRV.QParamSpecSys.RegisterBoundsTransport.resourceImage',
            'FormalRV.QParamSpecSys.BorrowedAncillaAdmission.supported',
            'FormalRV.Examples.GE2021PreparationShared.PlacementAdmission.bounds',
            'FormalRV.Examples.GE2021PreparationShared.WholeStatic.actual',
            'FormalRV.Examples.GE2021PreparationShared.WholeCertificate.certificate',
            'FormalRV.Examples.GE2021PreparationShared.WholeCertificate.upper',
            'FormalRV.Examples.GE2021PreparationShared.WholeCertificate.written_lower',
            'FormalRV.Examples.GE2021PreparationShared.WholeCertificate.every_schedule',
            'FormalRV.Examples.GE2021PreparationShared.WholeCertificate.realized_lower',
            'FormalRV.Examples.GE2021PreparationShared.WholeCertificate.all_machine_services',
            'FormalRV.Examples.GE2021PreparationShared.WholeCertificate.all_call_reservations',
            'FormalRV.Examples.GE2021PreparationShared.WholeCertificate.ssa',
            'FormalRV.Examples.GE2021PreparationShared.WholeAdmission.admitted'})
    assert required <= checked_names, ('missing required placement proofs', required - checked_names)
    proofs.bind_text('FormalRV.Examples.GE2021PreparationShared.Input.resource_source_text',
                    'FormalRV/Examples/GE2021PreparationShared/input.sysprog')
    proofs.bind_text('FormalRV.Examples.GE2021Readout.Input.resource_source_text',
                    'FormalRV/Examples/GE2021Readout/readout.sysprog')
    proofs.watched.update([Path(__file__), manifest, inputs_file])
    if include_composition:
        proofs.watched.add(composition_manifest)
    if include_closure:
        proofs.watched.add(closure_manifest)
    proofs.watched.update((ROOT / 'ftq_vm').glob('*.py'))
    proofs.watched.update(HERE / ('input.' + suffix) for suffix in ('qec', 'machine', 'sysspec', 'sysprog'))
    baseline = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine'
    proofs.watched.add(baseline)
    assert (HERE / 'input.machine').read_bytes() == baseline.read_bytes()
    # Preserve the scope of compiler evidence: native reproduction was established earlier.
    prior = HERE / 'AUDIT.json'
    proofs.watched.add(prior)
    previous = json.loads(prior.read_text(encoding='utf-8'))
    assert previous['status'] == 'PASS'
    for suffix in ('qec', 'machine', 'sysspec', 'sysprog'):
        path = HERE / ('input.' + suffix)
        assert previous['inputs_sha256'][str(path.relative_to(ROOT))] == digest(path)
    small = {
        'Steane_baseline': (13, 60400), 'Steane_slow_prepare': (12, 63400),
        'Steane_slow_route': (13, 101200), 'Steane_slow_decode': (13, 61400),
        'Surface_baseline': (17, 57900), 'Surface_slow_prepare': (15, 63100),
        'Surface_slow_route': (17, 100500), 'Surface_slow_decode': (17, 58900)}
    proofs.watched.update(HERE.parent / 'SharedPreparation' / (name + '.sysprog') for name in small)
    before = proofs.snapshot()
    report = {
        'status': 'PASS', 'checked_at': datetime.now(timezone.utc).isoformat(),
        'scope': 'Universal source-bound extraction contract and all symbolic preparation call sites.',
        'full_GE2021_resource_theorem': False, 'large_preparation_resource_theorem': False,
        'universal_public_extraction_boundary': True,
        'actual_nested_call_site_resource_assembly': True,
        'call_frame_peak_qubits_for_any_positive_repetition_count': 1358,
        'large_call_frame_control_repetitions': 100000,
        'decoder_batch_bits': 2184, 'decoder_batch_ns': 12000,
        'decoder_batch_required_bits_per_us': 182,
        'prior_compiler_reproduction_audit': 'AUDIT.json',
        'placement_controls': {}, 'rejections': {}, 'small_machine_controls': {}}
    if include_composition:
        report.update({
            'scope': 'Source-bound nested maintenance protocol, SSA, six service axes, and schedule-independent work floors; universal extraction boundary.',
            'maintenance_protocol_complete': True,
            'maintenance_source_bound_memory': True,
            'maintenance_opaque_memory_upper_qubits': 1358,
            'maintenance_resident_input_and_returned_qubits': 729,
            'maintenance_actual_public_service_reservations_admitted': True,
            'maintenance_unique_syndrome_records': 19656,
            'maintenance_service_axes': 6,
            'maintenance_completion_upper_ns': 11396320,
            'maintenance_routing_work': 113724000,
            'maintenance_scheduling_independent_lower_ns': 9477000,
            'prefix_and_release_resource_composition': False,
            'decoder_controls': {}})
    if include_closure:
        report.update({
            'scope': 'Complete canonical VMResources certificate for the entire standalone encoded-Y+ preparation fragment: physical and whole-call admission, declared upper bounds, allocation/record SSA, and independently admitted scheduling lower bounds. Not the complete cPrepMasked or GE2021 Shor program.',
            'prefix_and_release_resource_composition': True,
            'preparation_source_service_certificate': True,
            'preparation_complete_VMResources_certificate': True,
            'standalone_preparation_resource_theorem': True,
            'preparation_declared_register_bounds': True,
            'preparation_supported_opcodes_and_factory_admission': True,
            'preparation_physical_lifetime_execution': True,
            'preparation_physical_prefix_upper_qubits': 1358,
            'preparation_allocation_ssa': True,
            'preparation_whole_call_source_ownership': True,
            'preparation_canonical_source_obligations': True,
            'preparation_historical_allocation_names': 20385,
            'preparation_actual_source_witness': {'n': 17},
            'preparation_all_source_call_returns_completed': True,
            'preparation_opaque_memory_upper_qubits': 1358,
            'preparation_initial_and_final_owned_qubits': 0,
            'preparation_completion_upper_ns': 11396320,
            'preparation_routing_work': 116922000,
            'preparation_scheduling_independent_lower_ns': 9743500,
            'preparation_scheduling_independent_lower_qubits': 729,
            'encoder_once_checked_instructions': 2498,
            'encoder_local_lifetime_blocks': 79,
            'encoder_largest_checked_local_allocation': 22,
            'allocation_release_controls': {}})
    result = execute(parse_source(HERE / 'input.sysprog'))
    assert (result['operations'], result['peak_qubits'], result['final_time_ns'],
            result['reserved_peak_qubits'], result['reserved_until_ns']) == (
                166868, 1358, 11396320, 1358, 11396320)
    assert not result['missing_public_interfaces']
    report['preparation_vm'] = {key: result[key] for key in (
        'operations', 'peak_qubits', 'final_time_ns', 'reserved_peak_qubits',
        'reserved_until_ns', 'service_peaks', 'lower_bound_evidence')}
    print('PASS: actual preparation VM: 1358 qubits, 11396320 ns', flush=True)
    text = read_program(HERE / 'input.sysprog').replace('\r\n', '\n')
    with tempfile.TemporaryDirectory(prefix='ge2021_placement_audit_') as folder:
        for data, workspace, records, epoch, count in (
                (0, 729, 0, 36800, 1), (37, 2000, 11, 120000, 3), (729, 4000, 10000, 73000, 7)):
            control = placed_control(text, data, workspace, records, epoch, count)
            name = f'base_{data}_workspace_{workspace}_records_{records}_calls_{count}'
            path = Path(folder) / (name + '.sysprog')
            path.write_text(control, encoding='utf-8')
            observed = execute(parse_source(path))
            assert (observed['peak_qubits'], observed['reserved_peak_qubits'],
                    observed['final_time_ns'], observed['reserved_until_ns']) == (
                        1358, 1358, epoch + count * 365800, epoch + count * 365800)
            assert not observed['missing_public_interfaces']
            report['placement_controls'][name] = {key: observed[key] for key in (
                'peak_qubits', 'final_time_ns', 'reserved_peak_qubits', 'reserved_until_ns')}
            print('PASS: relocated VM control ' + name, flush=True)
        bad = {
            'overlapping_workspace': text.replace(
                '2184*rv_maint_decode + 728*rv_maint_round + 729',
                '2184*rv_maint_decode + 728*rv_maint_round + 728'),
            'hidden_pending_syndrome': text.replace('pending: syndrome[cbase:cbase + 727]', 'pending: none'),
            'under_reserved_workspace': text.replace('private_qubits: 629 total', 'private_qubits: 628 total')}
        for name, altered in bad.items():
            assert altered != text
            path = Path(folder) / (name + '.sysprog')
            path.write_text(altered, encoding='utf-8')
            try:
                execute(parse_source(path))
            except VMError as error:
                assert error.info['code'] == 'GADGET_INTERFACE', error.info
                report['rejections'][name] = error.info
            else:
                raise AssertionError('invalid boundary accepted: ' + name)
            print('PASS: rejected ' + name, flush=True)
        if include_composition:
            # Keep the entire real preparation. Change only the tested field/effect.
            # Tighten the helper's conservative public envelope along with the machine,
            # so a capacity refusal must also be witnessed by actual primitive demand.
            decoder_controls = {
                'classical_at_exact_182': (
                    text.replace('classical_data_bandwidth: 192 bits/us',
                                 'classical_data_bandwidth: 182 bits/us'), None),
                'classical_below_182': (
                    text.replace('classical_data_bandwidth: 192 bits/us',
                                 'classical_data_bandwidth: 181 bits/us'), 'SERVICE_CAPACITY'),
                'no_decoder_slots': (
                    text.replace('decoders: 12 total', 'decoders: 0 total'), 'SERVICE_CAPACITY'),
                'decoder_exceeds_reserved_gap': (
                    text.replace('decoder_latency_ns: 12000 ns', 'decoder_latency_ns: 12001 ns')
                        .replace('decode_syndrome=12000', 'decode_syndrome=12001')
                        .replace('react=12000', 'react=12001'), 'CALL_SERVICE_CAPACITY'),
                'missing_decoder': (
                    '\n'.join(line for line in text.splitlines()
                              if '-> decode_syndrome' not in line) + '\n', 'PENDING_SYNDROME')}
            for name, (altered, expected_error) in decoder_controls.items():
                assert altered != text
                path = Path(folder) / (name + '.sysprog')
                path.write_text(altered, encoding='utf-8')
                try:
                    observed = execute(parse_source(path))
                except VMError as error:
                    assert expected_error is not None, error.info
                    # Exact VM codes are checked below; a parser/contract error cannot
                    # stand in for the intended capacity or protocol refusal.
                    assert error.info['code'] == expected_error, (name, error.info)
                    if name == 'classical_below_182':
                        assert error.info['resource'] == 'classical_data_bandwidth', error.info
                        assert (error.info['required'], error.info['capacity']) == (182, 181), error.info
                    elif name == 'no_decoder_slots':
                        assert error.info['resource'] == 'decoders', error.info
                        assert (error.info['required'], error.info['capacity']) == (1, 0), error.info
                    elif name == 'decoder_exceeds_reserved_gap':
                        assert error.info['resource'] == 'decoders', error.info
                        assert (error.info['required'], error.info['capacity']) == (13, 12), error.info
                    report['decoder_controls'][name] = error.info
                else:
                    assert expected_error is None, ('invalid decoder model accepted', name)
                    assert (observed['peak_qubits'], observed['final_time_ns']) == (1358, 11396320)
                    assert observed['service_peaks']['classical_data_bandwidth'] == 182
                    report['decoder_controls'][name] = {
                        'peak_qubits': observed['peak_qubits'], 'final_time_ns': observed['final_time_ns']}
                print('PASS: decoder control ' + name, flush=True)
        if include_closure:
            controls = {
                'ancilla_bandwidth_below_20': (text.replace('ancilla_bandwidth: 20 qubits/us',
                    'ancilla_bandwidth: 19 qubits/us'), 'SERVICE_CAPACITY'),
                'missing_final_release': (text.split('  for 0 <= rv_release_present < 1 every 0 ns:')[0], 'ANCILLA_LEAK'),
                'retired_allocation_name_reused': (text.replace(
                    '2184*rv_maint_decode + 728*rv_maint_round + 729',
                    'rv_maint_round*728 + 729'), 'SSA_REALLOCATION'),
                'opaque_calls_overlap_one_ns': (text.replace(
                    'every 353800 ns:', 'every 353799 ns:'), 'CALL_OWNERSHIP'),
                'ancilla_register_one_short': (text.replace(
                    'program[data: 0, ancilla: 20385',
                    'program[data: 0, ancilla: 20384'), 'REGISTER_BOUNDS'),
                'syndrome_register_one_short': (text.replace(
                    'c: 19656, syndrome: 19656]:',
                    'c: 19656, syndrome: 19655]:'), 'REGISTER_BOUNDS'),
                'qubits_at_1358': (text.replace('qubits: 20000000 total', 'qubits: 1358 total'), None),
                'qubits_below_1358': (text.replace('qubits: 20000000 total', 'qubits: 1357 total'), 'QUBIT_CAPACITY')}
            for name, (altered, expected_error) in controls.items():
                assert altered != text
                path = Path(folder) / (name + '.sysprog')
                path.write_text(altered, encoding='utf-8')
                try:
                    observed = execute(parse_source(path))
                except VMError as error:
                    assert error.info['code'] == expected_error, (name, error.info)
                    if name == 'ancilla_bandwidth_below_20':
                        assert error.info['resource'] == 'ancilla_bandwidth'
                        assert (error.info['required'], error.info['capacity']) == (20, 19)
                    if name == 'qubits_below_1358':
                        assert (error.info['required'], error.info['capacity']) == (1358, 1357)
                    if name == 'ancilla_register_one_short':
                        assert error.info['time_ns'] == 11078920, error.info
                        assert "('ancilla', 20384)" in error.info['message'], error.info
                    if name == 'syndrome_register_one_short':
                        assert error.info['time_ns'] == 11383620, error.info
                        assert "('syndrome', 19655)" in error.info['message'], error.info
                    if name == 'retired_allocation_name_reused':
                        assert error.info['time_ns'] == 2809120, error.info
                        assert "('ancilla', 729)" in error.info['message'], error.info
                    if name == 'opaque_calls_overlap_one_ns':
                        assert error.info['time_ns'] == 2089519, error.info
                        assert "('ancilla', 0)" in error.info['message'], error.info
                    report['allocation_release_controls'][name] = error.info
                else:
                    assert expected_error is None, ('invalid allocation/release accepted', name)
                    assert (observed['peak_qubits'], observed['final_time_ns']) == (1358, 11396320)
                    report['allocation_release_controls'][name] = {
                        'peak_qubits': observed['peak_qubits'], 'final_time_ns': observed['final_time_ns']}
                print('PASS: allocation/release control ' + name, flush=True)
    for name, expected in small.items():
        result = execute(parse_source(HERE.parent / 'SharedPreparation' / (name + '.sysprog')))
        assert (result['peak_qubits'], result['final_time_ns']) == expected
        report['small_machine_controls'][name] = list(expected)
    print('PASS: eight machine/code controls', flush=True)
    stamp = time.monotonic()
    audit_name = 'closure' if include_closure else ('composition' if include_composition else 'placement')
    report['clean_check_invocations'] = proofs.independent_import(
        ROOT / ('compiler/_scratch/resource-review/' + audit_name + '-independent.lean'))
    report['independent_import_seconds'] = time.monotonic() - stamp
    assert proofs.snapshot() == before, 'watched inputs changed during audit'
    report['proofs'] = proofs.modules
    report['inputs_sha256'] = before
    report['wall_seconds'] = time.monotonic() - started
    (HERE / (audit_name.upper() + '_AUDIT.json')).write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: ' + ('complete standalone preparation VM resource certificate' if include_closure else
          ('nested maintenance composition' if include_composition else 'universal extraction boundary'))
          + '; full GE2021 remains open', flush=True)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--composition', action='store_true',
                        help='Also audit the composed maintenance protocol, service and lower-bound proofs.')
    parser.add_argument('--closure', action='store_true',
                        help='Also audit the complete standalone preparation VM certificate and both bounds.')
    parser.add_argument('--reuse-audit', type=Path,
                        help='Immutable earlier PASS snapshot for identical proof dependency closures.')
    arguments = parser.parse_args()
    try:
        main(arguments.composition, arguments.closure, arguments.reuse_audit)
    except Exception as error:
        name = 'closure' if arguments.closure else ('composition' if arguments.composition else 'placement')
        (HERE / (name.upper() + '_AUDIT.json')).write_text(json.dumps({
            'status': 'FAIL', 'checked_at': datetime.now(timezone.utc).isoformat(),
            'full_GE2021_resource_theorem': False,
            'error': str(error)[-2000:]}, indent=2) + '\n', encoding='utf-8')
        raise
