"""Independently import local resource proofs and bind them to the regenerated VM inputs."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.lean_modules import module_path
CLEAN = re.compile(r'verifier ACCEPTS `([^`]+)`')
SHARED = re.compile(r'sharing ACCEPTS `([^`]+)` via `([^`]+)`: (\d+) nodes')
BAD = re.compile(r'error:|error\(|PANIC|verifier REJECTS|sorryAx|failed to write')
MODULES = [
    ('FormalRV.QParamSpecSys.Parametric.UniformCallSpecifications', 'uniform-specs.log', 2),
    ('FormalRV.QParamSpecSys.Tests.UniformCallSpecificationsTests', 'uniform-specs-tests.log', 5),
    ('FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryOne', 'closed-call-one.log', 4),
    ('FormalRV.QParamSpecSys.Tests.ClosedCallMemoryOneTests', 'closed-call-one-tests.log', 5),
    ('FormalRV.QParamSpecSys.CallMemory.CallMemoryAssembly', 'cached-memory.log', 4),
    ('FormalRV.QParamSpecSys.Machine.DecoderInputTime', 'decoder-input-time.log', 9),
    ('FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionReturn', 'lifetime-selection-return.log', 4),
    ('FormalRV.Examples.GE2021Const.Resource', 'ge2021-const-selected.log', 20),
    ('FormalRV.Examples.GE2021Const.CertificateRegression', 'ge2021-const-regression.log', 34),
]


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def run(args, timeout=240):
    result = subprocess.run([str(arg) for arg in args], cwd=ROOT, capture_output=True,
                            text=True, encoding='utf-8', timeout=timeout,
                            env=dict(os.environ, LEAN_NUM_THREADS='1'))
    text = result.stdout + result.stderr
    assert result.returncode == 0 and not BAD.search(text), text[-6000:]
    return text


def main():
    run([sys.executable, '-X', 'utf8', HERE / 'audit.py'])
    vm = json.loads((HERE / 'VM_AUDIT.json').read_text(encoding='utf-8'))
    assert vm['status'] == 'PASS' and vm['vm_cases'] == 254
    decoder_report = HERE.parent / 'SizedDecode/AUDIT.json'
    decoder = json.loads(decoder_report.read_text(encoding='utf-8'))
    assert decoder['status'] == 'PASS' and decoder['readout_compiles']
    assert decoder['readout_admitted']
    for path, expected in decoder['watched_sha256'].items():
        assert digest(ROOT / path) == expected, ('stale decoder audit', path)
    routing_report = HERE.parent / 'RoutingLadder/AUDIT.json'
    routing = json.loads(routing_report.read_text(encoding='utf-8'))
    assert routing['status'] == 'PASS' and routing['full_readout_admitted']
    for path, expected in routing['watched_sha256'].items():
        assert digest(ROOT / path) == expected, ('stale routing audit', path)
    watched = {Path(__file__), HERE / 'audit.py', HERE / 'VM_AUDIT.json', ROOT / 'lean-toolchain'}
    watched.add(decoder_report)
    watched.add(routing_report)
    watched.update(ROOT / path for path in vm['hashes'])
    declarations, sharing, modules = [], [], {}
    for module, log, count in MODULES:
        relative = Path(*module.split('.'))
        source = ROOT / relative.with_suffix('.lean')
        artifact = ROOT / '.lake/build/lib/lean' / relative.with_suffix('.olean')
        logfile = SCRATCH / ('sized-' + module.replace('.', '-') + '.log')
        text = logfile.read_text(encoding='utf-8')
        assert not BAD.search(text), text[-5000:]
        assert artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns
        assert all(len(line) <= 100 for line in source.read_text(encoding='utf-8').splitlines())
        found = CLEAN.findall(text)
        assert len(set(found)) == len(found) == count, (module, len(found), count)
        declarations.extend(found)
        sharing.extend(SHARED.findall(text))
        watched.update([source, artifact, logfile])
        modules[module] = dict(bytes=artifact.stat().st_size, declarations=found)
    command = module_path('FormalRV.QParamSpecSys', 'ResourceCertificateCommand')
    watched.update([ROOT / (command + '.lean'),
                    ROOT / ('.lake/build/lib/lean/' + command + '.olean')])
    watched.update((ROOT / 'FormalRV/QParamSpecSys').rglob('*.lean'))
    for directory in ['CallMemory', 'ScheduledExtraction', 'AncillaPreparation',
                      'MachineSensitivity', 'SystemResources']:
        watched.update((ROOT / 'FormalRV/Examples' / directory).glob('*.sysprog'))
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    imported = SCRATCH / 'GE2021ConstImport.lean'
    imported.write_text('\n'.join([f'import {module}' for module, _, _ in MODULES] +
        ['set_option maxHeartbeats 8000000', 'set_option Elab.async false'] +
        [f'#verify_clean {name}' for name in declarations] +
        [f'#verify_shared {name} via {family} within {count}'
         for name, family, count in sharing]) + '\n', encoding='utf-8')
    text = run(['lake', 'env', 'lean', '--tstack=65536', '-M4000', imported])
    assert CLEAN.findall(text) == declarations and SHARED.findall(text) == sharing
    logfile = SCRATCH / 'ge2021-const-import.log'
    logfile.write_text(text + '\nExitCode=0\n', encoding='utf-8')
    tests = run([sys.executable, '-X', 'utf8', '-m', 'unittest',
                 'ftq_vm.test_machine_sensitivity', 'ftq_vm.test_scheduled_extraction',
                 'ftq_vm.test_ancilla_preparation', 'ftq_vm.test_parametric_call_scopes'])
    (SCRATCH / 'ge2021-const-vm-tests.log').write_text(tests, encoding='utf-8')
    after = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    assert before == after, 'input changed during audit'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='Complete finite GE2021 cPrepConst component resource certificate, plus local rules.',
        complete_paper_resource_certificates=0,
        full_readout_compiles=vm['readout_compiled'], variable_decoder_timing_integrated=True,
        full_readout_admitted=True, full_readout_lean_certificate=False,
        decoder_audit_sha256=digest(decoder_report), routing_audit_sha256=digest(routing_report),
        bounds=dict(qubits_min=2187, qubits_max=2187, runtime_min_ns=40, runtime_max_ns=120),
        clean_check_invocations=2 * len(declarations), proof_sharing_checks=2 * len(sharing),
        proof_sharing=[dict(theorem=name, family=family, nodes=int(count))
                       for name, family, count in sharing],
        vm_cases=254, vm_unit_tests=int(re.search(r'Ran (\d+) tests', tests)[1]),
        proof_modules=modules, watched_sha256=after, import_log_sha256=digest(logfile))
    (HERE / 'AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'bounds', 'clean_check_invocations',
        'proof_sharing_checks', 'vm_cases', 'vm_unit_tests', 'complete_paper_resource_certificates']},
        indent=2))


if __name__ == '__main__':
    main()
