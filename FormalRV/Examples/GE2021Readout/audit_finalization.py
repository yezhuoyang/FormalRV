"""Execute the first saved readout frame with its actual five-operation source suffix.

This is a component audit, not a certificate for the enclosing readout call or full Shor.
The loops and extraction calls are retained in the fixture.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from ftq_vm.sysprog import VMError, execute, parse_source
from FormalRV.Examples.GE2021Readout.audit_maintenance_chain import fixture as chain_fixture


def fixture():
    text = chain_fixture(9, 2)
    head, _ = text.split('  @29141640 ns syndrome[0:', 1)
    source = read_program(HERE / 'readout.sysprog').replace('\r\n', '\n')
    readout = source.split('\ngadget readout[', 1)[1].split('\nprogram[', 1)[0]
    lines = readout.splitlines()
    start = next(i for i, line in enumerate(lines)
                 if line.startswith('    @') and 'input_ns=102375 ns' in line)
    suffix = '\n'.join(line[2:] for line in lines[start:] if line.strip()) + '\n'
    return (head.replace('runtime: 29268015 ns', 'runtime: 29268715 ns')
            .replace('ancilla: 78679, c: 54, syndrome:',
                     'ancilla: 78679, c: 196939, syndrome:') + suffix)


def check():
    report = dict(scope='first saved zero-syndrome frame, actual source finalization; '
                        'enclosing caller and outer iterations not certified',
                  positive={}, rejected={})
    with tempfile.TemporaryDirectory(prefix='ge2021-finalization-') as directory:
        def run(label, text):
            path = Path(directory) / (label + '.sysprog')
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path), max_ops=600000)

        base = fixture()
        result = run('actual_source_suffix', base)
        expected = (493835, 2871, 29268715)
        actual = tuple(result[k] for k in ('operations', 'peak_qubits', 'final_time_ns'))
        assert actual == expected, (actual, expected)
        report['positive']['actual_source_suffix'] = {k: result[k] for k in
            ('operations', 'peak_qubits', 'final_time_ns', 'service_peaks')}
        # Keep the large prefix fixed: each control changes a finalization obligation only.
        variants = {
            'missing_active_decoder': ('\n'.join(line for line in base.splitlines()
                if 'input_ns=102375 ns' not in line) + '\n', 'PENDING_SYNDROME'),
            'missing_final_release': ('\n'.join(line for line in base.splitlines()
                if not ('release_ancilla  count=1  ancilla[rv_pabase + i*' in line)) + '\n',
                'ANCILLA_LEAK'),
            'classical_bandwidth_191': (base.replace('classical_data_bandwidth: 192 bits/us',
                'classical_data_bandwidth: 191 bits/us'), 'SERVICE_CAPACITY'),
        }
        for label, (text, expected_code) in variants.items():
            try:
                run(label, text)
            except VMError as error:
                assert error.info['code'] == expected_code, (label, error.info)
                report['rejected'][label] = error.info
            else:
                raise AssertionError(f'invalid finalization accepted: {label}')
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proofs', action='store_true',
                        help='also independently import the saved closure theorems')
    args = parser.parse_args()
    if not args.proofs:
        print(json.dumps(check(), indent=2))
        return
    from scripts.system_resource_audit import ProofInputs
    manifest = HERE / 'proofs.json'
    data_manifest = HERE / 'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, json.loads(data_manifest.read_text(encoding='utf-8')))
    modules = ['FormalRV.QParamSpecSys.Decode.ProtocolRecordBoundary'] + [
        'FormalRV.Examples.GE2021Readout.' + name for name in [
            'PrefixRecordInterface', 'MaintenanceRecordInterface', 'FinalizationSource',
            'FinalizationLifetime', 'FinalizationProtocol', 'ClosedIterationExecution',
            'ClosedIterationResources']]
    for module in modules:
        inputs.checked(module, ROOT / logs[module])
    for declaration, path in [
        ('FormalRV.Examples.GE2021Readout.Input.resource_source_text', HERE / 'readout.sysprog'),
        ('FormalRV.Examples.GE2021Round.Resource.resource_source_text',
         HERE.parent / 'GE2021Round/round.sysprog'),
        ('FormalRV.Examples.GE2021Round.RepetitionInput.source_text',
         HERE.parent / 'GE2021Round/repetition.sysprog')]:
        inputs.bind_text(declaration, path)
    inputs.watched.update([Path(__file__), manifest, data_manifest,
        HERE / 'audit_maintenance_chain.py', HERE / 'audit_active_handoff.py',
        HERE / 'audit_maintenance_source.py'])
    inputs.watched.update((ROOT / 'ftq_vm').glob('*.py'))
    before = inputs.snapshot()
    print('Checking the actual finalization and three refusal controls in the VM.', flush=True)
    report = check()
    print('Independently importing the closed component resource proof.', flush=True)
    report['clean_check_invocations'] = inputs.independent_import(
        ROOT / 'compiler/_scratch/resource-review/GE2021ReadoutFinalizationImport.lean')
    after = inputs.snapshot()
    assert before == after, 'proof or VM inputs changed during finalization audit'
    report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        component_resource_proved=True, full_readout_resource_proved=False,
        complete_paper_resource_certificates=0, proofs=inputs.modules,
        watched_sha256=after, resource_bounds=dict(
            qubits_upper=2871, qubits_lower=2187, completion_upper_ns=29268715,
            fixed_routing_lower_ns=28512000, routing_work=342144000,
            capacities_parameterized=True, primitive_latencies_fixed=True))
    (HERE / 'FINALIZATION_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n',
                                                encoding='utf-8')
    print(json.dumps({k: report[k] for k in ['status', 'scope', 'resource_bounds',
          'full_readout_resource_proved', 'clean_check_invocations']}, indent=2))


if __name__ == '__main__':
    main()
