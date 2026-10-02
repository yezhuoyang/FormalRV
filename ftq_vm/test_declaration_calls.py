"""Call declaration transport with opaque resource reservations on four machines."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/DeclarationCalls'
CASES = [('parallel', 1000, 6, 6, [0, 0]),
         ('qubits_limited', 2000, 4, 4, [0, 1000]),
         ('bandwidth_limited', 2000, 4, 4, [0, 1000]),
         ('slower', 2000, 6, 6, [0, 0])]


class DeclarationCallTests(unittest.TestCase):
    def test_actual_frames_and_machine_sensitive_call_schedules(self):
        for name, runtime, actual, reserved, starts in CASES:
            with self.subTest(name=name):
                source = parse_source(ROOT / f'{name}.sysprog')
                result = execute(source)
                self.assertEqual(result['final_time_ns'], runtime)
                self.assertEqual(result['peak_qubits'], actual)
                self.assertEqual(result['reserved_peak_qubits'], reserved)
                self.assertEqual(sorted(call['start_ns'] for call in result['calls']), starts)
                ops, _ = expand(source)
                allocations = [op for op in ops if op.kind == 'request_ancilla']
                expected = {('ancilla', i) for i in (0, 1, 10, 11, 12, 13)}
                self.assertEqual({q for op in allocations for q in op.qubits}, expected)
                self.assertEqual(sum(len(op.qubits) for op in allocations), 6)
                releases = [op for op in ops if op.kind == 'release_ancilla']
                self.assertEqual({q for op in releases for q in op.qubits}, expected)
                self.assertTrue(all(call['returned_ancilla_qubits'] == 0 for call in result['calls']))

    def refuse(self, name, old, new, codes):
        text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
        self.assertIn(old, text)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutation.sysprog'
            path.write_text(text.replace(old, new, 1), encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertIn(caught.exception.info['code'], codes)

    def test_local_memory_summary_and_declared_service_profile(self):
        text = read_program(ROOT / 'parallel.sysprog').replace('\r\n', '\n')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'six_qubits.sysprog'
            path.write_text(text.replace('qubits: 8 total', 'qubits: 6 total', 1), encoding='utf-8')
            result = execute(parse_source(path))
        self.assertEqual(result['reserved_peak_qubits'], 6)
        self.assertEqual(sorted(call['reserved_peak_qubits'] for call in result['calls']), [2, 4])
        self.refuse('parallel', 'ancilla_bandwidth: 8 qubits/us',
                    'ancilla_bandwidth: 6 qubits/us', ['CALL_SERVICE_CAPACITY'])

    def test_headers_and_names_cannot_shrink_or_alias(self):
        self.refuse('parallel', 'program[data: 0, ancilla: 14',
                    'program[data: 0, ancilla: 13', ['REGISTER_BOUNDS'])
        self.refuse('parallel', 'prepare(10, 4, 77)', 'prepare(0, 4, 77)',
                    ['DEPENDENCY_ORDER'])

    def test_actual_argument_controls_are_enforced(self):
        self.refuse('parallel', 'prepare(10, 4, 77)', 'prepare(10, 4)', ['ARITY'])


if __name__ == '__main__':
    unittest.main()
