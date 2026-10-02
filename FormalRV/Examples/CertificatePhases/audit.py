"""Independent imports and stale/missing-stage rejection for saved resource certificates."""
from datetime import datetime, timezone
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from scripts.system_resource_audit import ProofInputs
from ftq_vm.sysprog import execute, parse_source, VMError


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', action='store_true', help='rebuild stale proof dependencies first')
    args = parser.parse_args()
    manifest = HERE / 'proofs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    source_manifest = HERE / 'inputs.json'
    source_inputs = json.loads(source_manifest.read_text(encoding='utf-8'))
    if args.build:
        from scripts.system_resource_build import refresh
        refresh(ROOT, logs, source_inputs=source_inputs)
    inputs = ProofInputs(ROOT, source_inputs)
    inputs.bind_text('FormalRV.Examples.CertificatePhases.resource_source_text',
                     HERE.parent / 'SharedMaintenance/b2_r1.sysprog')
    for module, log in logs.items():
        inputs.checked(module, ROOT / log)
    # Its checks refer to the two leaf-ownership declarations already registered above.
    # Keep the module and log watched/imported, and recheck each declaration once.
    inputs.modules['FormalRV.Examples.CertificatePhases.StrategyChecks'] = []
    source = HERE.parent / 'SharedMaintenance/b2_r1.sysprog'
    lease_source = HERE / 'lease_reordering.sysprog'
    inputs.watched.update([Path(__file__), manifest, source_manifest,
                           ROOT / 'scripts/system_resource_build.py',
                           source, lease_source])
    inputs.watched.update((ROOT / 'ftq_vm').glob('*.py'))
    before = inputs.snapshot()
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  scope='saved phases of the unchanged canonical resource certificate',
                  proofs=inputs.modules, rejected={})
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        altered = folder / 'changed.sysprog'
        text = read_program(source).replace('\r\n', '\n')
        assert 'qubits: 9 total' in text
        altered.write_text(text.replace('qubits: 9 total', 'qubits: 10 total', 1), encoding='utf-8')
        # A different machine is a different proof input even if its physical capacity is larger.
        trials = [
            ('changed_machine', 2, altered.as_posix()),
            ('missing_middle', 6, source.relative_to(ROOT).as_posix()),
        ]
        for name, phase, path in trials:
            probe = folder / (name + '.lean')
            probe.write_text('import FormalRV.Examples.CertificatePhases.Input\n'
                'namespace FormalRV.Examples.CertificatePhases\n'
                f'set_option sys.resource.phase {phase}\n'
                f'sys_certify_scheduled_resources from "{path}"\n'
                'end FormalRV.Examples.CertificatePhases\n', encoding='utf-8')
            result = subprocess.run(['lake', 'env', 'lean', '--tstack=65536', '-M4000', str(probe)],
                cwd=ROOT, capture_output=True, text=True, encoding='utf-8', timeout=120,
                env=dict(os.environ, LEAN_NUM_THREADS='1'))
            output = result.stdout + result.stderr
            assert result.returncode != 0 and 'system certificate construction stopped' in output, output
            assert 'verifier ACCEPTS `FormalRV.Examples.CertificatePhases.vm_certificate`' not in output
            report['rejected'][name] = 'kernel prerequisite failed; no final certificate'
        lease = execute(parse_source(lease_source))
        assert (lease['operations'], lease['peak_qubits'], lease['final_time_ns']) == (4, 3, 11)
        report['lease_control'] = {key: lease[key] for key in
                                  ['operations', 'peak_qubits', 'final_time_ns']}
        lease_text = read_program(lease_source).replace('\r\n', '\n')
        for name, old, new in [
            ('ancilla_bandwidth', 'ancilla_bandwidth: 91 qubits/us', 'ancilla_bandwidth: 90 qubits/us'),
            ('early_release', '@11 ns  release_ancilla', '@10 ns  release_ancilla'),
            ('physical_capacity', 'qubits: 3 total', 'qubits: 2 total'),
        ]:
            assert old in lease_text
            path = folder / ('lease_' + name + '.sysprog')
            path.write_text(lease_text.replace(old, new, 1), encoding='utf-8')
            try:
                execute(parse_source(path))
            except VMError as error:
                report['rejected']['lease_' + name] = error.info
            else:
                raise AssertionError('invalid lease control admitted: ' + name)
    result = execute(parse_source(source))
    assert (result['peak_qubits'], result['final_time_ns']) == (9, 20400)
    report['vm'] = {key: result[key] for key in
                    ['peak_qubits', 'final_time_ns', 'reserved_until_ns', 'operations']}
    report['clean_check_invocations'] = inputs.independent_import(SCRATCH / 'CertificatePhasesImport.lean')
    after = inputs.snapshot()
    assert before == after, 'proof inputs changed during audit'
    report['watched_sha256'] = after
    (HERE / 'AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'clean_check_invocations', 'rejected', 'vm']}, indent=2))


if __name__ == '__main__':
    main()
