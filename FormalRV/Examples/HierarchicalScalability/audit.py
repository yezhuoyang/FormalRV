"""Check compiler structure, shared Lean proofs and finite independent VM executions."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
sys.path.insert(0, str(ROOT))
from scripts.program_sources import iter_programs, read_program, read_program_bytes
from ftq_vm.sysprog import execute, parse_source
from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.test_compact_guarded_frames import CASES

CLEAN = re.compile(r'verifier ACCEPTS `([^`]+)`')
SHARED = re.compile(r'sharing ACCEPTS `([^`]+)` via `([^`]+)`: (\d+) nodes')
BAD = re.compile(r'error:|error\(|PANIC|verifier REJECTS|sorryAx')
MODULES = [
    ('FormalRV.Verifier.ProofSharing', 'proof-sharing.log', 4),
    ('FormalRV.Examples.HierarchicalScalability.Proofs', 'hierarchical-sharing.log', 11),
]


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def run(command, cwd=ROOT, timeout=180):
    result = subprocess.run(command, cwd=cwd, env=dict(os.environ, LEAN_NUM_THREADS='1'),
                            capture_output=True, text=True, encoding='utf-8', timeout=timeout)
    output = result.stdout + result.stderr
    assert result.returncode == 0, output[-5000:]
    return output


def main():
    watched = {Path(__file__), ROOT / 'lean-toolchain'}
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  scope='Proof reuse at large counts; finite VM audit; no complete paper claim.',
                  literal_outputs={}, guarded_instances={}, proof_modules={})
    compiler_sources = ['lib/legacy_r2/resource_schedule.ml', 'test/nested_compact_routing.ml',
                        'test/compact_routing.ml', 'test/resource_schedule.ml']
    watched.update(ROOT / 'compiler' / name for name in compiler_sources)
    executables = [ROOT / 'compiler/_build_resource_review/default/test' / (name + '.exe')
                   for name in ['nested_compact_routing', 'compact_routing', 'resource_schedule']]
    watched.update(executables)
    for executable in executables:
        assert executable.stat().st_mtime_ns >= max(
            (ROOT / 'compiler' / name).stat().st_mtime_ns for name in compiler_sources[:1])
    watched.update((ROOT / 'ftq_vm').glob('*.py'))
    watched.update(iter_programs(ROOT / 'FormalRV/Examples/MachineParameters', '*.sysprog'))
    watched.add(ROOT / 'FormalRV/Examples/MachineParameters/expected.json')
    watched.update(ROOT / 'FormalRV/Examples/CompactRouting' / name
                   for name in ['fast.sysprog', 'history.sysprog'])
    watched.update(ROOT / f'FormalRV/Examples/CompactGuardedFrames/{name}.sysprog'
                   for name, _, _ in CASES)
    for name in ['fast', 'slow']:
        watched.update([HERE / f'literal_{name}.sysprog',
                        ROOT / f'FormalRV/Examples/NestedCompactRouting/{name}.sysprog'])
    for module, log, _ in MODULES:
        relative = Path(*module.split('.'))
        watched.update([ROOT / relative.with_suffix('.lean'), SCRATCH / log,
                        ROOT / '.lake/build/lib/lean' / relative.with_suffix('.olean')])
    for family in ['NestedCompactRouting/FullAdmission', 'CompactGuardedFrames/FastNamedAdmission',
                   'CompactGuardedFrames/NamedSerialAdmission']:
        watched.add(ROOT / f'FormalRV/Examples/{family}.lean')
        watched.add(ROOT / f'.lake/build/lib/lean/FormalRV/Examples/{family}.olean')
    initial = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    with tempfile.TemporaryDirectory() as temporary:
        output = Path(temporary)
        report['compiler_tests'] = [run([str(executables[0]), str(output)]),
                                    run([str(executables[1])]), run([str(executables[2])])]
        for name, period, lower in [('fast', 1200, 1000), ('slow', 2000, 2000)]:
            generated = output / f'literal_{name}.sysprog'
            fixture = HERE / generated.name
            assert generated.read_bytes() == read_program_bytes(fixture)
            symbolic = ROOT / f'FormalRV/Examples/NestedCompactRouting/{name}.sysprog'
            assert (output / f'{name}.sysprog').read_bytes() == read_program_bytes(symbolic)
            watched.update([fixture, symbolic])
            text = read_program(fixture).replace('\r\n', '\n')
            assert text.count('for 0 <=') == 2 and text.count('call internalRoute') == 1
            result = execute(parse_source(fixture))
            assert result['operations'] == 18 and len(result['calls']) == 6
            assert result['final_time_ns'] == result['reserved_until_ns'] == 6 * period
            assert result['peak_qubits'] == result['reserved_peak_qubits'] == 4
            assert result['lower_bound_evidence']['time_ns'] >= 6 * lower
            report['literal_outputs'][name] = dict(sha256=digest(fixture),
                lines=len(text.splitlines()), time_ns=result['final_time_ns'], peak_qubits=4,
                vm_lower_time_ns=result['lower_bound_evidence']['time_ns'])
        for name, period, peak in CASES:
            fixture = ROOT / f'FormalRV/Examples/CompactGuardedFrames/{name}.sysprog'
            watched.add(fixture)
            original = read_program(fixture).replace('\r\n', '\n')
            for count in [0, 1, 2, 3]:
                path = output / 'guarded.sysprog'
                path.write_text(original.replace('witness n=2', f'witness n={count}'),
                                encoding='utf-8')
                result = audit_guard_paths(parse_source(path))
                assert result['resource_admitted'] and result['paths_checked'] == 4 ** count
                assert result['maximum_path_time_ns'] == period * count
                assert result['maximum_reserved_until_ns'] == period * count
                assert result['maximum_path_qubits'] == (peak if count else 2)
                assert result['lower_bound_evidence']['time_ns'] >= 700 * count
                report['guarded_instances'][f'{name}-{count}'] = dict(
                    paths=result['paths_checked'], time_ns=period * count,
                    peak_qubits=result['maximum_path_qubits'])

    tests = ['ftq_vm.test_nested_compact_routing', 'ftq_vm.test_compact_guarded_frames',
             'ftq_vm.test_machine_parameters', 'ftq_vm.test_compact_boundary_memory']
    report['vm_regressions'] = run([sys.executable, '-X', 'utf8', '-m', 'unittest', *tests])
    assert 'Ran 22 tests' in report['vm_regressions'] and 'OK' in report['vm_regressions']
    watched.update((ROOT / 'ftq_vm').glob('*.py'))
    watched.update(iter_programs(ROOT / 'FormalRV/Examples/MachineParameters', '*.sysprog'))
    watched.add(ROOT / 'FormalRV/Examples/MachineParameters/expected.json')
    watched.update(ROOT / 'FormalRV/Examples/CompactRouting' / name
                   for name in ['fast.sysprog', 'history.sysprog'])
    declarations, sharing = [], []
    for module, log, count in MODULES:
        relative = Path(*module.split('.'))
        source = ROOT / relative.with_suffix('.lean')
        artifact = ROOT / '.lake/build/lib/lean' / relative.with_suffix('.olean')
        logfile = SCRATCH / log
        text = logfile.read_text(encoding='utf-8')
        assert 'ExitCode=0' in text and not BAD.search(text), text[-4000:]
        assert artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns
        assert all(len(line) <= 100 for line in source.read_text(encoding='utf-8').splitlines())
        found = CLEAN.findall(text)
        assert len(found) == count and len(set(found)) == count
        declarations.extend(found)
        sharing.extend(SHARED.findall(text))
        watched.update([source, artifact, logfile])
        report['proof_modules'][module] = dict(artifact_bytes=artifact.stat().st_size,
                                                declarations=found)
    for family in ['NestedCompactRouting/FullAdmission', 'CompactGuardedFrames/FastNamedAdmission',
                   'CompactGuardedFrames/NamedSerialAdmission']:
        watched.add(ROOT / f'FormalRV/Examples/{family}.lean')
        watched.add(ROOT / f'.lake/build/lib/lean/FormalRV/Examples/{family}.olean')
    assert len(declarations) == len(set(declarations)) == 15
    assert len(sharing) == 13
    instances = {name.rsplit('.', 1)[-1]: int(count) for name, _, count in sharing}
    assert instances['nestedSmall'] == instances['nestedLarge'] == 23
    assert instances['parallelSmall'] == instances['parallelLarge'] == 11
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    imported = SCRATCH / 'HierarchicalSharingImport.lean'
    imported.write_text('\n'.join([f'import {module}' for module, _, _ in MODULES] +
        ['set_option maxHeartbeats 8000000', 'set_option Elab.async false'] +
        [f'#verify_clean {name}' for name in declarations] +
        [f'#verify_shared {name} via {family} within {count}'
         for name, family, count in sharing]) + '\n', encoding='utf-8')
    start = time.perf_counter()
    text = run(['lake', 'env', 'lean', '--tstack=65536', '-M4000', str(imported)], timeout=180)
    report['independent_import_seconds'] = time.perf_counter() - start
    assert not BAD.search(text) and CLEAN.findall(text) == declarations
    assert SHARED.findall(text) == sharing
    logfile = SCRATCH / 'hierarchical-sharing-import.log'
    logfile.write_text(text + '\nExitCode=0\n', encoding='utf-8')
    after = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    assert initial == before == after, 'inputs changed during compiler, VM or proof audit'
    report.update(proof_nodes=instances, clean_check_invocations=30, proof_sharing_checks=26,
                  guarded_paths=sum(row['paths'] for row in report['guarded_instances'].values()),
                  vm_unit_tests=22, imported_sha256=digest(imported),
                  import_log_sha256=digest(logfile), watched_sha256=after,
                  literal_outputs_have_universal_lean_certificate=False,
                  complete_paper_certificates=0)
    (HERE / 'AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: 30 clean checks, 26 sharing checks, two compiler outputs, '
          '510 guarded paths and 22 VM tests.')


if __name__ == '__main__':
    main()
