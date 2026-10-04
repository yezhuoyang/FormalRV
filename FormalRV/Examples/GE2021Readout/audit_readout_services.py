"""Audit full-readout service admission and machine-capacity sensitivity.

The Lean result covers services and instruction durations. Memory/protocol/SSA closure
of the full readout and the complete paper resource theorem remain separate obligations.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from ftq_vm.sysprog import VMError, execute, parse_source


def replace_machine(text, **values):
    old = next(line for line in text.splitlines() if line.startswith('machine {'))
    new = old
    for key, value in values.items():
        new, count = re.subn(r'\b' + key + r': \d+ ', f'{key}: {value} ', new)
        assert count == 1, key
    return text.replace(old, new)


def refined(text):
    text, count = re.subn(r'(spec surfaceRound:\n)  resource \{[^\n]+\}',
        r'\1  resource { qubits: 1358 total, runtime: 353800 ns, gates: 12 total, '
        'factories: 0 total, decoders: 0 total, classical_data_bandwidth: 12 bits/us, '
        'qubit_routing_bandwidth: 12 qubits/us, ancilla_bandwidth: 18 qubits/us, '
        'pending_syndrome_bits: 728 total }', text)
    assert count == 1
    text, count = re.subn(r'(spec readout:\n)  resource \{[^\n]+\}',
        r'\1  resource { qubits: 2871 total, runtime: 116787945 ns, gates: 12 total, '
        'factories: 0 total, decoders: 1 total, classical_data_bandwidth: 192 bits/us, '
        'qubit_routing_bandwidth: 12 qubits/us, ancilla_bandwidth: 20 qubits/us }', text)
    assert count == 1
    text = replace_machine(text, qubits=2871, factories=0, max_parallel_gates=12, decoders=1)
    return text.replace('factories=28', 'factories=0')


def check(saved_vm=None):
    source = HERE / 'readout.sysprog'
    text = read_program(source).replace('\r\n', '\n')
    digest = hashlib.sha256(read_program_bytes(source)).hexdigest()
    baseline = execute(parse_source(source), max_ops=1600000) if saved_vm is None else saved_vm
    assert baseline['status'] == 'PASS' and baseline['source_sha256'] == digest
    keys = ['operations', 'peak_qubits', 'reserved_peak_qubits', 'final_time_ns',
            'reserved_until_ns', 'service_peaks', 'reserved_service_peaks']
    report = dict(source_sha256=digest, baseline={k: baseline[k] for k in keys},
                  positive={}, rejected={})
    tight = refined(text)
    first, count = re.subn(r'(?m)^  for 0 <= i < .*? every (.*):$',
                          r'  for 0 <= i < 1 every \1:', tight)
    assert count == 1
    with tempfile.TemporaryDirectory(prefix='ge2021-readout-services-') as directory:
        def run(label, content):
            path = Path(directory) / (label+'.sysprog')
            path.write_text(content, encoding='utf-8')
            return execute(parse_source(path), max_ops=1600000)

        for label, content in [('tight_full_readout', tight), ('wider_first_iteration',
                replace_machine(first, qubits=4000, max_parallel_gates=24, decoders=2,
                                classical_data_bandwidth=384, qubit_routing_bandwidth=24,
                                ancilla_bandwidth=40))]:
            print('VM positive: '+label, flush=True)
            result = run(label, content)
            assert result['peak_qubits'] == result['reserved_peak_qubits'] == 2871
            assert result['final_time_ns'] == (107127345 if label == 'tight_full_readout' else 29268715)
            assert result['operations'] == (1481505 if label == 'tight_full_readout' else 493835)
            report['positive'][label] = {k: result[k] for k in keys}

        for label, values in [
            ('gate_slots_11', dict(max_parallel_gates=11)),
            ('decoder_slots_0', dict(decoders=0)),
            ('classical_bandwidth_191', dict(classical_data_bandwidth=191)),
            ('routing_bandwidth_11', dict(qubit_routing_bandwidth=11)),
            ('ancilla_bandwidth_19', dict(ancilla_bandwidth=19)),
            ('physical_qubits_2870', dict(qubits=2870)),
        ]:
            print('VM negative: '+label, flush=True)
            try:
                run(label, replace_machine(first, **values))
            except VMError as error:
                assert error.info['code'] in {'SERVICE_CAPACITY', 'CALL_SERVICE_CAPACITY',
                                              'QUBIT_CAPACITY', 'CALL_QUBIT_CAPACITY'}, error.info
                report['rejected'][label] = error.info
            else:
                raise AssertionError('under-capacity machine accepted: '+label)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proofs', action='store_true')
    parser.add_argument('--saved-vm', type=Path)
    args = parser.parse_args()
    saved = None if args.saved_vm is None else json.loads(args.saved_vm.read_text(encoding='utf-8'))
    if not args.proofs:
        print(json.dumps(check(saved), indent=2))
        return
    from scripts.system_resource_audit import ProofInputs
    manifest, data_manifest = HERE/'proofs.json', HERE/'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, json.loads(data_manifest.read_text(encoding='utf-8')))
    modules = ['FormalRV.QParamSpecSys.Services.SequentialServiceContract',
               'FormalRV.QParamSpecSys.Normalization.NormalizedServiceContract'] + [
        'FormalRV.Examples.GE2021Readout.'+name for name in
        ['CallerSurgery', 'CallerServicePhases', 'CallerMaintenanceServices', 'ReadoutServices',
         'ReadoutServiceCapacity']]
    for module in modules:
        inputs.checked(module, ROOT/logs[module])
    for declaration, path in [
        ('FormalRV.Examples.GE2021Readout.Input.resource_source_text', HERE/'readout.sysprog'),
        ('FormalRV.Examples.GE2021Round.Resource.resource_source_text',
         HERE.parent/'GE2021Round/round.sysprog'),
        ('FormalRV.Examples.GE2021Round.RepetitionInput.source_text',
         HERE.parent/'GE2021Round/repetition.sysprog')]:
        inputs.bind_text(declaration, path)
    inputs.watched.update([Path(__file__), manifest, data_manifest])
    inputs.watched.update((ROOT/'ftq_vm').glob('*.py'))
    if args.saved_vm:
        inputs.watched.add(args.saved_vm.resolve())
    before = inputs.snapshot()
    audit_started = time.perf_counter()
    report = check(saved)
    report['vm_controls_seconds'] = round(time.perf_counter()-audit_started, 3)
    print('Independently importing the saved full-readout service proof.', flush=True)
    import_started = time.perf_counter()
    report['clean_check_invocations'] = inputs.independent_import(
        ROOT/'compiler/_scratch/resource-review/GE2021ReadoutServicesImport.lean')
    report['fresh_proof_import_seconds'] = round(time.perf_counter()-import_started, 3)
    after = inputs.snapshot()
    assert before == after, 'proof or audit inputs changed during the audit'
    report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='full small-witness readout service admission; fixed primitive latencies',
        all_six_service_axes_proved=True, full_readout_upper_resource_proved=False,
        complete_paper_resource_certificates=0, proofs=inputs.modules, watched_sha256=after)
    (HERE/'READOUT_SERVICES_AUDIT.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({k: report[k] for k in ['status', 'scope', 'all_six_service_axes_proved',
        'full_readout_upper_resource_proved', 'clean_check_invocations']}, indent=2))


if __name__ == '__main__':
    main()
