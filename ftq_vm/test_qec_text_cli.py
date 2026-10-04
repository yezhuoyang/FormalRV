"""Public direct-QEC command controls; never invoke the QPPM/R1 pipeline."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from ftq_vm.sysprog import execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / 'FormalRV/Examples/PaperExtraction'
# A private dune build dir (never compiler/_build, which other sessions use); dune skips `_`-prefixed dirs.
BUILD_DIR = Path(os.environ.get('QEC_SYS_BUILD_DIR', ROOT / 'compiler/_scratch/vmtest-qec_sys'))
_EXE = []


def qec_sys():
    """The qec_sys.exe of the current compiler sources: $QEC_SYS when set, otherwise built once per
    session from compiler/ into BUILD_DIR (incremental across runs)."""
    if not _EXE:
        if os.environ.get('QEC_SYS'):
            _EXE.append(Path(os.environ['QEC_SYS']))
        else:
            env = os.environ.copy()
            if os.name == 'nt':
                env['PATH'] = str(Path(os.environ.get('LOCALAPPDATA', '')) / 'opam/4.14.1/bin') + os.pathsep + env['PATH']
            dune = shutil.which('dune', path=env['PATH'])
            if not dune:
                raise unittest.SkipTest('dune is required to build compiler/bin/qec_sys.exe (or set QEC_SYS)')
            result = subprocess.run([dune, 'build', '--build-dir', str(BUILD_DIR), '-j', '2', 'bin/qec_sys.exe'],
                                    cwd=ROOT / 'compiler', env=env, capture_output=True, text=True,
                                    encoding='utf-8', timeout=900)
            if result.returncode:
                raise RuntimeError('qec_sys build failed:\n' + result.stderr[-2500:])
            _EXE.append(BUILD_DIR / 'default/bin/qec_sys.exe')
    return _EXE[0]


class QecTextCliTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = qec_sys()

    def invoke(self, source, machine=None, spec=None):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory) / 'input'
            base.with_suffix('.qec').write_text(source, encoding='utf-8')
            base.with_suffix('.machine').write_text(machine or (FIXTURE / 'one.machine').read_text(encoding='utf-8'), encoding='utf-8')
            default_spec = (FIXTURE / 'one.sysspec').read_text(encoding='utf-8').replace(
                'resource { qubits: 10 total, runtime: 25700 ns }',
                'resource { qubits_min: 9 total, qubits: 10 total, runtime_min: 10550 ns, runtime: 25700 ns }')
            base.with_suffix('.sysspec').write_text(spec if spec is not None else default_spec, encoding='utf-8')
            target = base.with_suffix('.sysprog')
            target.write_text('EXISTING OUTPUT\n', encoding='utf-8')
            result = subprocess.run([str(self.exe), str(base.with_suffix('.qec')), '--machine',
                                     str(base.with_suffix('.machine')), '--system-spec',
                                     str(base.with_suffix('.sysspec')), '-o', str(target)],
                                    capture_output=True, text=True, encoding='utf-8', timeout=90)
            if result.returncode:
                self.assertEqual(target.read_text(encoding='utf-8'), 'EXISTING OUTPUT\n')
                return result, None
            return result, execute(parse_source(target))

    def test_direct_source_compiles_and_independent_vm_admits(self):
        result, audit = self.invoke(read_program(FIXTURE / 'one.qec').replace('\r\n', '\n'))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual((audit['peak_qubits'], audit['final_time_ns']), (10, 25700))

    def test_unsupported_source_reports_line_and_preserves_output(self):
        text = read_program(FIXTURE / 'one.qec').replace('\r\n', '\n')
        result, _ = self.invoke(text + 'unknown statement\n')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('line ', result.stderr)

    def test_incomplete_declared_code_is_never_replaced_by_surface_registry(self):
        text = read_program(FIXTURE / 'one.qec').replace('\r\n', '\n')
        text = '\n'.join(line for line in text.splitlines() if not line.strip().startswith('stab '))
        result, _ = self.invoke(text)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('not well formed', result.stderr)

    def test_missing_machine_unit_preserves_existing_output(self):
        text = read_program(FIXTURE / 'one.qec').replace('\r\n', '\n')
        machine = (FIXTURE / 'one.machine').read_text(encoding='utf-8').replace('102000 total', '102000')
        result, _ = self.invoke(text, machine)
        self.assertNotEqual(result.returncode, 0)

    def test_missing_program_contract_preserves_existing_output(self):
        text = read_program(FIXTURE / 'one.qec').replace('\r\n', '\n')
        result, _ = self.invoke(text, spec='')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('missing system resource contract for program', result.stderr)

    def test_missing_generated_helper_contract_preserves_existing_output(self):
        # Large generated helpers require contracts too, independently of whether
        # the scheduler can improve the supplied implementation.
        component = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25'
        text = read_program(component / 'one.qec').replace('\r\n', '\n')
        result, _ = self.invoke(text, machine=(component / 'one.machine').read_text(encoding='utf-8'),
                                spec='spec program:\n  resource { qubits_min: 625 total, qubits: 626 total, runtime_min: 10550 ns, runtime: 1261000 ns }\n')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('missing', result.stderr)
        self.assertIn('surfaceRound', result.stderr)

    def test_direct_compilation_requires_an_explicit_lower_bound(self):
        text = read_program(FIXTURE / 'one.qec').replace('\r\n', '\n')
        result, _ = self.invoke(text, spec=(FIXTURE / 'one.sysspec').read_text(encoding='utf-8'))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('explicitly declare qubits_min', result.stderr)

    def test_missing_factory_is_reported_before_physical_lowering(self):
        text = read_program(FIXTURE / 'one.qec').replace('\r\n', '\n')
        # The undeclared delivery register would also fail physical lowering;
        # the missing service contract must be diagnosed first.
        program = text.index('program[')
        header_end = text.index('\n', program)
        text = text[:header_end + 1] + '  1 magic |T> -> LogicalAncilla[0,1)\n'
        machine = (FIXTURE / 'one.machine').read_text(encoding='utf-8').split('spec factory:')[0]
        result, _ = self.invoke(text, machine=machine)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('spec factory', result.stderr)
        self.assertIn('input preflight', result.stderr)


if __name__ == '__main__':
    unittest.main()
