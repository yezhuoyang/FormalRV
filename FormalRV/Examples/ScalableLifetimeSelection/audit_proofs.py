"""Require exported kernel proofs, fresh independent import, and the matching VM controls."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.lean_modules import module_name

EXAMPLE = 'FormalRV.Examples.ScalableLifetimeSelection.'
FRAMEWORK = 'FormalRV.QParamSpecSys'
MODULES = [
    (module_name(FRAMEWORK, 'LifetimeSelection'), 'LifetimeSelection-build.log', 16),
    (module_name(FRAMEWORK, 'LifetimeSelectionAssembly'), 'LifetimeSelectionAssembly-build.log', 1),
    (EXAMPLE + 'Inputs', 'LifetimeSelectionInputs-build.log', 27),
    (EXAMPLE + 'Selections', 'LifetimeSelections-build.log', 8),
    (EXAMPLE + 'Controls', 'LifetimeSelectionControls-build.log', 6),
    (EXAMPLE + 'ResidentInput', 'LifetimeSelectionResidentInput-build.log', 9),
    (EXAMPLE + 'Resident', 'LifetimeSelectionResident-build.log', 2),
    (EXAMPLE + 'Bounds', 'LifetimeSelectionBounds-build.log', 5),
    (EXAMPLE + 'Factory', 'LifetimeSelectionFactory-build.log', 13),
]
NAMESPACES = {module_name(FRAMEWORK, name): f'{FRAMEWORK}.{name}'
              for name in ('LifetimeSelection', 'LifetimeSelectionAssembly')}
BAD = re.compile(r'error:|error\(|PANIC|verifier REJECTS|sorryAx')
CLEAN = re.compile(r'verifier ACCEPTS `([^`]+)`')


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    vm = json.loads((HERE / 'VM_AUDIT.json').read_text(encoding='utf-8'))
    assert vm['status'] == 'PASS' and len(vm['observations']) == 4 and len(vm['refusals']) == 18
    assert vm['vm_sha256'] == digest(ROOT / 'ftq_vm/sysprog.py')
    assert vm['driver_sha256'] == digest(HERE / 'audit_vm.py')
    watched = [Path(__file__), HERE / 'audit_vm.py', HERE / 'VM_AUDIT.json',
               ROOT / 'ftq_vm/sysprog.py', ROOT / 'lean-toolchain']
    for name, observation in vm['observations'].items():
        path = HERE / f'{name}.sysprog'
        assert digest(path) == observation['sha256'], f'stale VM observation: {path}'
        watched.append(path)
    factory_path = ROOT / vm['factory_control']['path']
    assert digest(factory_path) == vm['factory_control']['sha256']
    watched.append(factory_path)
    declarations, records = [], {}
    for module, log_name, expected in MODULES:
        relative = Path(*module.split('.'))
        source = ROOT / relative.with_suffix('.lean')
        artifact = ROOT / '.lake/build/lib/lean' / relative.with_suffix('.olean')
        log_path = SCRATCH / log_name
        output = log_path.read_text(encoding='utf-8')
        assert 'ExitCode=0' in output and not BAD.search(output), log_path
        names = CLEAN.findall(output)
        assert len(names) == expected and len(set(names)) == expected, (module, names)
        namespace = NAMESPACES.get(module, module)
        assert all(name.startswith(namespace + '.') for name in names), module
        assert artifact.is_file() and artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns
        assert all(len(line) <= 100 for line in source.read_text(encoding='utf-8').splitlines())
        declarations.extend(names)
        watched.extend([source, artifact, log_path])
        records[module] = dict(source_sha256=digest(source), artifact_sha256=digest(artifact),
                               artifact_bytes=artifact.stat().st_size, declarations=names,
                               log_sha256=digest(log_path))
    assert len(declarations) == len(set(declarations)) == 87
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    imported = SCRATCH / 'LifetimeSelectionIndependentImport.lean'
    imported.write_text('\n'.join([f'import {module}' for module, _, _ in MODULES] +
        ['set_option maxHeartbeats 64000000', 'set_option Elab.async false'] +
        [f'#verify_clean {name}' for name in declarations]) + '\n', encoding='utf-8')
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    completed = subprocess.run(['lake', 'env', 'lean', '--tstack=65536', '-M6000', str(imported)],
                               cwd=ROOT, env=env, encoding='utf-8', errors='strict',
                               capture_output=True, timeout=300)
    output = completed.stdout + completed.stderr
    log_path = SCRATCH / 'LifetimeSelection-independent-import.log'
    log_path.write_text(output + f'\nExitCode={completed.returncode}\n', encoding='utf-8')
    assert completed.returncode == 0 and not BAD.search(output), output[-5000:]
    assert CLEAN.findall(output) == declarations, 'independent import omitted a declaration'
    after = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    assert before == after, 'proof/VM inputs changed during the audit'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  declarations=87, clean_check_invocations=174, modules=records,
                  independent_import_sha256=digest(imported),
                  independent_log_sha256=digest(log_path), watched_sha256=before,
                  inputs_unchanged_during_verification=True, complete_small_programs=4,
                  reused_factory_control=True, vm_rejections=18, full_ge2021_lifetime_certificate=False,
                  scope='Canonical localized lifetime infrastructure and exact small text programs.')
    (HERE / 'PROOF_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: 174 clean checks across 87 declarations; four new programs and factory control; '
          '18 VM refusals.')


if __name__ == '__main__':
    main()
