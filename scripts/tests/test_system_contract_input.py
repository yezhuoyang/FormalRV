"""Exercise the real compiler driver: explicit/sibling contracts reach scheduling."""
from pathlib import Path
import os
import subprocess
import tempfile
import unittest

from ftq_vm.sysprog import execute, parse_source
from scripts.program_sources import read_program_bytes

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / 'FormalRV/Examples/ContractInputs/parallel_frames'
COMPILER = Path(os.environ.get('FORMALRV_COMPILER',
    ROOT / 'compiler/_build_system_contracts/default/bin/main.exe'))


class ContractInputTests(unittest.TestCase):
    def fixture(self, directory):
        base = Path(directory) / 'input'
        for suffix in ['.qppm', '.machine', '.sysspec']:
            base.with_suffix(suffix).write_bytes(read_program_bytes(FIXTURE.with_suffix(suffix)))
        return base

    def compile(self, base, *args):
        return subprocess.run([str(COMPILER), 'sys', str(base.with_suffix('.qppm')),
            '-o', str(base.with_suffix('.qec')), *args], cwd=ROOT,
            text=True, encoding='utf-8', capture_output=True, timeout=60)

    def assert_parallel(self, base):
        result = execute(parse_source(base.with_suffix('.sysprog')))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (14, 50))
        text = base.with_suffix('.sysprog').read_text(encoding='utf-8')
        self.assertEqual(text.count('spec flip:'), 1)
        self.assertEqual(text.count('spec program:'), 1)

    def test_sibling_input(self):
        with tempfile.TemporaryDirectory() as directory:
            base = self.fixture(directory)
            result = self.compile(base)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assert_parallel(base)

    def test_explicit_input(self):
        with tempfile.TemporaryDirectory() as directory:
            base = self.fixture(directory)
            selected = Path(directory) / 'selected.sysspec'
            base.with_suffix('.sysspec').rename(selected)
            result = self.compile(base, '--system-spec', str(selected))
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assert_parallel(base)

    def test_malformed_input_refused_without_output(self):
        with tempfile.TemporaryDirectory() as directory:
            base = self.fixture(directory)
            base.with_suffix('.sysspec').write_text(
                'spec program:\n resource { qubits: 14, runtime: 50 ns }\n', encoding='utf-8')
            result = self.compile(base)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('SYSTEM SPEC', result.stdout + result.stderr)
            self.assertFalse(base.with_suffix('.sysprog').exists())

    def test_lower_is_idempotent_with_carried_contracts(self):
        with tempfile.TemporaryDirectory() as directory:
            base = self.fixture(directory)
            result = self.compile(base)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            before = base.with_suffix('.sysprog').read_bytes()
            result = subprocess.run([str(COMPILER), 'lower', directory, '--check'], cwd=ROOT,
                text=True, encoding='utf-8', capture_output=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn('0 differ from disk, 0 refused', result.stdout)
            self.assertEqual(before, base.with_suffix('.sysprog').read_bytes())

    def test_understated_gadget_runtime_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            base = self.fixture(directory)
            contract = base.with_suffix('.sysspec')
            contract.write_text(contract.read_text(encoding='utf-8').replace(
                'runtime: 50 ns', 'runtime: 49 ns', 1), encoding='utf-8')
            result = self.compile(base)
            self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertFalse(base.with_suffix('.sysprog').exists())

    def test_understated_space_and_program_runtime_refused(self):
        for old, new in [('qubits: 7 total', 'qubits: 2 total'),
                         ('qubits: 14 total', 'qubits: 13 total'),
                         ('qubits: 14 total, runtime: 50 ns', 'qubits: 14 total, runtime: 49 ns')]:
            with self.subTest(bound=old), tempfile.TemporaryDirectory() as directory:
                base = self.fixture(directory)
                contract = base.with_suffix('.sysspec')
                contract.write_text(contract.read_text(encoding='utf-8').replace(old, new, 1),
                                    encoding='utf-8')
                result = self.compile(base)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertFalse(base.with_suffix('.sysprog').exists())


if __name__ == '__main__':
    unittest.main()
