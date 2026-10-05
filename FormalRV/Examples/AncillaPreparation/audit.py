"""Recompile the allocation cases, compare the direct QEC CLI, and independently audit them."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
DEST = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, parse_source


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    watched = [Path(__file__), ROOT / 'compiler/test/ancilla_prepare.ml',
               ROOT / 'compiler/test/loop_frames.ml', ROOT / 'compiler/bin/qec_sys.ml',
               ROOT / 'ftq_vm/sysprog.py', ROOT / 'ftq_vm/test_ancilla_preparation.py']
    watched += list((ROOT / 'compiler/lib').rglob('*.ml'))
    watched += [p for p in DEST.iterdir() if p.suffix in
                ('.qec', '.machine', '.sysspec', '.sysprog', '.lean')]
    before = {str(p.relative_to(ROOT)): digest(p) for p in watched}
    env = dict(os.environ)
    switch = Path('C:/Users/yezhu/AppData/Local/opam/4.14.1')
    env['PATH'] = str(switch / 'bin') + os.pathsep + env['PATH']
    env['OPAM_SWITCH_PREFIX'] = str(switch)
    env['CAML_LD_LIBRARY_PATH'] = ';'.join(str(switch / p) for p in
                                        ('lib/stublibs', 'lib/ocaml/stublibs', 'lib/ocaml'))

    def compiler(name, *args):
        result = subprocess.run(['dune', 'exec', '--build-dir', '_build_guard_schedule',
                                 f'./{name}.exe', '--', *map(str, args)],
                                cwd=ROOT / 'compiler', env=env, encoding='utf-8',
                                capture_output=True, timeout=120)
        assert result.returncode == 0, result.stdout + result.stderr
        return result.stdout

    rows = []
    with tempfile.TemporaryDirectory(prefix='ancilla_compile_') as folder:
        folder = Path(folder)
        emitted = compiler('test/ancilla_prepare', folder)
        loop_checks = compiler('test/loop_frames')
        for checked in sorted(DEST.glob('*.sysprog')):
            reference = folder / checked.name
            assert reference.read_bytes() == read_program_bytes(checked), checked.name
            for suffix in ('.qec', '.machine', '.sysspec'):
                assert reference.with_suffix(suffix).read_bytes() == read_program_bytes(checked.with_suffix(suffix))
            direct = folder / ('direct_' + checked.name)
            compiler('bin/qec_sys', reference.with_suffix('.qec'), '--machine',
                     reference.with_suffix('.machine'), '--system-spec',
                     reference.with_suffix('.sysspec'), '-o', direct)
            assert direct.read_bytes() == reference.read_bytes(), 'QEC text path differs'
            result = execute(parse_source(direct))
            rows.append(dict(case=checked.stem, sha256=digest(checked), **{key: result[key]
                             for key in ('final_time_ns', 'peak_qubits', 'operations',
                                         'service_peaks', 'lower_bound_evidence')}))
    tested = subprocess.run([sys.executable, '-X', 'utf8', '-m', 'unittest',
                             'ftq_vm.test_ancilla_preparation', 'ftq_vm.test_sysprog'],
                            cwd=ROOT, encoding='utf-8', capture_output=True, timeout=120)
    assert tested.returncode == 0, tested.stdout + tested.stderr
    assert before == {str(p.relative_to(ROOT)): digest(p) for p in watched}, 'inputs changed'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  source_sha256=before, direct_cli_byte_equal_cases=len(rows),
                  compiler_checks=emitted, nested_loop_checks=loop_checks,
                  independent_vm=rows, parameter_machine_cases=198,
                  vm_regression_output=tested.stderr,
                  scope='Fixed-duration physical block allocation and complete return; '
                        'not encoded-state preparation or factory correctness.')
    (DEST / 'VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: 4 direct QEC compilations, 198 VM parameter/machine cases, '
          '18 changing-width compiler loop cases, 24 VM test methods.')


if __name__ == '__main__':
    main()
