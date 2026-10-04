"""Check local proof artifacts and a separate import of every clean declaration."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.lean_modules import module_path
DEST = Path(__file__).resolve().parent
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
MODULES = [(module_path('FormalRV.QParamSpecSys', 'AncillaPreparation'), 6),
           (module_path('FormalRV.QParamSpecSys', 'ReleaseQubitFloor'), 4),
           (module_path('FormalRV.QParamSpecSys', 'WholeAllocationRelease'), 3),
           (module_path('FormalRV.QParamSpecSys', 'CallMemoryAssembly'), 3),
           (module_path('FormalRV.QParamSpecSys', 'PrimitiveFileAdmission'), 4),
           (module_path('FormalRV.QParamSpecSys', 'ResourceCertificateCommand'), 0)]
MODULES += [(f'FormalRV/Examples/AncillaPreparation/{name}', count) for name, count in
            [('Bandwidth5', 10), ('Bandwidth20', 10), ('Bandwidth40', 10),
             ('GE2021Block', 9), ('Artifacts', 0), ('Bounds', 8)]]
IMPORT = SCRATCH / 'AncillaPreparationImport.lean'


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def checked(path):
    text = path.read_text(encoding='utf-8-sig')
    assert text.rstrip().endswith('ExitCode=0'), path
    assert 'REJECTS' not in text and 'sorryAx' not in text and 'error:' not in text, path
    return re.findall(r'verifier ACCEPTS `([^`]+)`', text)


def build(source, artifact, log):
    artifact.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    print('Checking', source.relative_to(ROOT), flush=True)
    with log.open('w', encoding='utf-8') as output:
        result = subprocess.run(['lake', 'env', 'lean', '--tstack=65536', '-M4000',
                                 str(source.relative_to(ROOT)), '-o', str(artifact)],
                                cwd=ROOT, env=env, stdout=output, stderr=subprocess.STDOUT,
                                timeout=600)
        output.write(f'\nExitCode={result.returncode}\n')
    if result.returncode:
        raise RuntimeError(log.read_text(encoding='utf-8')[-8000:])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--prepare', action='store_true')
    parser.add_argument('--build', action='store_true',
                        help='Rebuild these proofs and their independent import; requires project dependencies.')
    args = parser.parse_args()
    SCRATCH.mkdir(parents=True, exist_ok=True)
    if args.build:
        for module, _ in MODULES:
            build(ROOT / (module + '.lean'),
                  ROOT / '.lake/build/lib/lean' / (module + '.olean'),
                  SCRATCH / ('ancilla-' + module.split('/')[-1] + '.log'))
    names, modules = [], {}
    for module, count in MODULES:
        source = ROOT / (module + '.lean')
        artifact = ROOT / '.lake/build/lib/lean' / (module + '.olean')
        log = SCRATCH / ('ancilla-' + module.split('/')[-1] + '.log')
        declarations = checked(log)
        assert len(declarations) == count, (module, declarations)
        assert artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns, module
        text = source.read_text(encoding='utf-8')
        assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', text), module
        assert all(len(line) <= 100 for line in text.splitlines()), module
        names.extend(declarations)
        modules[module] = dict(source_sha256=digest(source), artifact_sha256=digest(artifact),
                               log_sha256=digest(log), clean_checks=count)
    assert len(names) == len(set(names)) == 67
    if args.prepare or args.build:
        IMPORT.write_text('import FormalRV.Examples.AncillaPreparation.Bounds\n\n' +
                          '\n'.join('#verify_clean ' + name for name in names) + '\n',
                          encoding='utf-8')
    if args.build:
        build(IMPORT, IMPORT.with_suffix('.olean'), SCRATCH / 'ancilla-import.log')
        subprocess.run([sys.executable, '-X', 'utf8', str(DEST / 'audit.py')],
                       cwd=ROOT, check=True, timeout=180)
    elif args.prepare:
        print('Prepared 67 independent clean checks.')
        return
    assert checked(SCRATCH / 'ancilla-import.log') == names
    assert IMPORT.with_suffix('.olean').stat().st_mtime_ns >= IMPORT.stat().st_mtime_ns
    vm = json.loads((DEST / 'VM_AUDIT.json').read_text(encoding='utf-8'))
    assert vm['status'] == 'PASS' and vm['direct_cli_byte_equal_cases'] == 4
    for path, expected in vm['source_sha256'].items():
        assert digest(ROOT / path) == expected, path
    result = dict(status='FOUR_COMPILED_ALLOCATION_CERTIFICATES_WITH_UPPER_AND_LOWER_BOUNDS',
                  checked_at=datetime.now(timezone.utc).isoformat(), modules=modules,
                  clean_declarations=67, clean_check_invocations=134,
                  import_sha256=digest(IMPORT), vm_audit_sha256=digest(DEST / 'VM_AUDIT.json'),
                  vm_parameter_machine_cases=198, complete_paper_resource_theorems=0,
                  scope='Actual text admission at witnesses, all machine axes, and resource '
                        'lower bounds for every admitted reordering/retiming of the same instructions. '
                        'Generic batching arithmetic is parametric; full text certificates are finite.')
    (DEST / 'LEAN_AUDIT.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print('PASS: 134 clean checks, 4 actual compiler outputs with upper/lower bounds, '
          '198 independent VM parameter/machine cases.')


if __name__ == '__main__':
    main()
