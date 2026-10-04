"""Audit saved extraction frames with real caller storage and changing machine limits."""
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


def resident_control(source, calls=3):
    # Keep the exact compiled extraction implementation and contracts. Only the caller
    # changes: three resident data patches and 55 caller-owned ancillas survive all calls.
    prefix, original = source.split('\nprogram[', 1)
    assert original and 'gadget surfaceRound[' in prefix
    if calls == 0:
        # This control only prepares and releases ancillas; it has no readout/decode chain.
        # Its universal time floor is the 400-ns preparation latency.
        assert prefix.count('runtime_min: 12700 ns') == 1
        prefix = prefix.replace('runtime_min: 12700 ns', 'runtime_min: 400 ns')
    return prefix + f'''
program[data: 2187, ancilla: {55+728*calls}, c: 0, syndrome: {728*calls}]:
  for 0 <= prep < 7 every 400 ns:
    @0 ns  request_ancilla  count=7  ancilla[prep*7:prep*7+6]
  @2800 ns  request_ancilla  count=6  ancilla[49:54]
  for 0 <= round < {calls} every 365800 ns:
    @3200 ns  call surfaceRound((round%3)*729, 55+round*728, round*728)
    @357000 ns  syndrome[round*728:round*728+727] -> decode_syndrome  rounds=1
  @{3200+365800*calls} ns  release_ancilla  count=55  ancilla[0:54]
'''


def historical_peak_control(control):
    prefix, body = control.split('\nprogram[', 1)
    _, body = body.split(']:\n', 1)
    shifted = re.sub(r'@(\d+) ns', lambda match: '@'+str(int(match[1])+40000)+' ns', body)
    return prefix + '''
program[data: 2187, ancilla: 2927, c: 0, syndrome: 2184]:
  for 0 <= prep_history < 98 every 400 ns:
    @0 ns  request_ancilla  count=7  ancilla[2239+prep_history*7:2245+prep_history*7]
  @39200 ns  request_ancilla  count=2  ancilla[2925:2926]
  @39600 ns  release_ancilla  count=688  ancilla[2239:2926]
''' + shifted


def vm_controls(source):
    control = resident_control(source)
    started = time.perf_counter()
    rejected, accepted = {}, {}
    with tempfile.TemporaryDirectory(prefix='ge2021-opaque-') as directory:
        path = Path(directory)/'resident.sysprog'

        def run(text):
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path), max_ops=50000)

        result = run(control)
        assert tuple(result[key] for key in ('operations', 'peak_qubits', 'reserved_peak_qubits',
                                             'final_time_ns', 'reserved_until_ns')) == (
            18264, 2871, 2871, 1100600, 1100600), result
        assert len(result['calls']) == 3
        accepted['resident_caller'] = {key: result[key] for key in (
            'operations', 'peak_qubits', 'reserved_peak_qubits', 'final_time_ns', 'service_peaks')}
        # The caller's actual lease order differs from the named port interface.
        reordered = run(control.replace('ancilla[prep*7:prep*7+6]',
                                        'ancilla[(6-prep)*7:(6-prep)*7+6]'))
        assert tuple(reordered[key] for key in ('operations', 'peak_qubits',
                     'reserved_peak_qubits', 'final_time_ns')) == (18264, 2871, 2871, 1100600)
        accepted['reversed_preparation_order'] = {key: reordered[key] for key in (
            'operations', 'peak_qubits', 'reserved_peak_qubits', 'final_time_ns')}
        # Exact memory demand: 2187 resident data + 55 caller ancillas + 629 private slots.
        tight = control.replace('qubits: 20000000 total', 'qubits: 2871 total', 1)
        assert run(tight)['reserved_peak_qubits'] == 2871
        accepted['machine_qubits_2871'] = True
        for calls in [0, 1, 5]:
            varied = run(resident_control(source, calls))
            expected_peak = 2871 if calls else 2242
            assert tuple(varied[key] for key in ('operations', 'peak_qubits',
                         'reserved_peak_qubits', 'final_time_ns', 'reserved_until_ns')) == (
                9+6085*calls, expected_peak, expected_peak, 3200+365800*calls,
                3200+365800*calls), varied
            accepted['loop_count_'+str(calls)] = {key: varied[key] for key in (
                'operations', 'peak_qubits', 'reserved_peak_qubits', 'final_time_ns')}
        historical = run(historical_peak_control(control))
        assert tuple(historical[key] for key in ('operations', 'peak_qubits',
                     'reserved_peak_qubits', 'final_time_ns', 'reserved_until_ns')) == (
            18364, 2875, 2875, 1140600, 1140600), historical
        accepted['historical_peak_retained'] = {key: historical[key] for key in (
            'operations', 'peak_qubits', 'reserved_peak_qubits', 'final_time_ns')}
        controls = {
            'machine_qubits_2870': (tight.replace('qubits: 2871 total', 'qubits: 2870 total', 1),
                                   {'QUBIT_CAPACITY'}),
            'private_aliases_caller': (control.replace('55+round*728', '54+round*728'),
                                      {'DOUBLE_ALLOCATION'}),
            'missing_caller_release': (control.replace(
                '  @1100600 ns  release_ancilla  count=55  ancilla[0:54]\n', ''), {'ANCILLA_LEAK'}),
        }
        for name, field, old, new in [
            ('gate_reservation_95', 'max_parallel_gates', 96, 95),
            ('decoder_reservation_11', 'decoders', 12, 11),
            ('classical_bandwidth_191', 'classical_data_bandwidth', 192, 191),
            ('routing_bandwidth_11', 'qubit_routing_bandwidth', 12, 11),
            ('ancilla_bandwidth_19', 'ancilla_bandwidth', 20, 19),
        ]:
            changed, replacements = re.subn(r'(?<=\b'+field+r': )'+str(old)+r'\b', str(new),
                                            control, count=1)
            assert replacements == 1
            controls[name] = (changed, {'SERVICE_CAPACITY'} if field == 'qubit_routing_bandwidth'
                              else {'CALL_SERVICE_CAPACITY'})
        for name, (text, codes) in controls.items():
            try:
                run(text)
            except VMError as failure:
                assert failure.info['code'] in codes, (name, failure.info)
                rejected[name] = failure.info
            else:
                raise AssertionError(('invalid control accepted', name))
    vm_seconds = round(time.perf_counter()-started, 3)
    return accepted, rejected, vm_seconds


def main():
    manifest, data_manifest = HERE/'proofs.json', HERE/'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, json.loads(data_manifest.read_text(encoding='utf-8')))
    for module in ['FormalRV.QParamSpecSys.SourceAssembly.SourceFamilyAssembly',
                   'FormalRV.QParamSpecSys.SourceAssembly.SourceActionCounts',
                   'FormalRV.QParamSpecSys.SourceAssembly.SourceActionProjection',
                   'FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemoryHistory',
                   'FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryCaller',
                   'FormalRV.QParamSpecSys.CallMemory.CallMemoryRules',
                   'FormalRV.QParamSpecSys.CallLeases.ClosedCallMemoryDecoded',
                   'FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryLoop',
                   'FormalRV.QParamSpecSys.CallLeases.CallMemoryPortTransport',
                   'FormalRV.QParamSpecSys.CallLeases.PrimitiveCallMemoryPorts',
                   'FormalRV.QParamSpecSys.SourceAssembly.SourcePrimitiveProjection',
                   'FormalRV.QParamSpecSys.SourceAssembly.SourceOptionalProjection',
                   'FormalRV.QParamSpecSys.CallLeases.CallMemoryTimeline',
                   'FormalRV.QParamSpecSys.CallLeases.CallMemoryRuleAssembly',
                   'FormalRV.Examples.GE2021Readout.ReadoutSourceLayout',
                   'FormalRV.Examples.GE2021Readout.ExtractionMemory',
                   'FormalRV.Examples.GE2021Readout.ExtractionLoopMemory',
                   'FormalRV.Examples.GE2021Readout.ReadoutMemoryPlan',
                   'FormalRV.Examples.GE2021Readout.ActiveExtractionMemory',
                   'FormalRV.Examples.GE2021Readout.MaintenanceMemory',
                   'FormalRV.Examples.GE2021Readout.MaintenanceMemoryLoop',
                   'FormalRV.Examples.GE2021Readout.CallerPrimitiveMemory',
                   'FormalRV.Examples.GE2021Readout.CallerMemoryPhases',
                   'FormalRV.Examples.GE2021Readout.CallerMemoryExecution',
                   'FormalRV.Examples.GE2021Readout.CallerMemorySource',
                   'FormalRV.Examples.GE2021Readout.ReadoutReservedMemory']:
        inputs.checked(module, ROOT/logs[module])
    inputs.bind_text('FormalRV.Examples.GE2021Readout.Input.resource_source_text',
                     HERE/'readout.sysprog')
    inputs.watched.update([Path(__file__), manifest, data_manifest, HERE/'readout.sysprog',
                           *(ROOT/'ftq_vm').glob('*.py')])
    before = inputs.snapshot()
    source = read_program(HERE/'readout.sysprog').replace('\r\n', '\n')
    accepted, rejected, vm_seconds = vm_controls(source)
    started = time.perf_counter()
    checks = inputs.independent_import(
        ROOT/'compiler/_scratch/resource-review/GE2021OpaqueAssemblyImport.lean')
    proof_seconds = round(time.perf_counter()-started, 3)
    after = inputs.snapshot()
    assert before == after, 'proof or audit input changed during audit'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='canonical opaque memory execution of the complete small-readout body',
        caller_actions=3336, opaque_extraction_calls=243, source_opaque_call_admission_proved=False,
        compact_caller_plan_proved=True, parametric_extraction_loop_memory_proved=True,
        actual_active_loop_memory_rule_proved=True, actual_maintenance_batch_memory_rule_proved=True,
        actual_maintenance_loop_memory_rule_proved=True,
        full_readout_reserved_memory_proved=True,
        complete_paper_resource_certificates=0, accepted=accepted, rejected=rejected,
        vm_seconds=vm_seconds, clean_check_invocations=checks,
        fresh_proof_import_seconds=proof_seconds, proofs=inputs.modules, watched_sha256=after)
    (HERE/'OPAQUE_ASSEMBLY_AUDIT.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'scope', 'vm_seconds',
        'clean_check_invocations', 'fresh_proof_import_seconds']}, indent=2))


if __name__ == '__main__':
    main()
