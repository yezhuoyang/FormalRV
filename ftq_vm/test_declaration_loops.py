"""Independent checks of R2 declaration inference followed by its actual scheduler."""
from collections import Counter
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/DeclarationLoops'
CASES = [('decreasing_fast', 11, 200, 2, [10, 9, 8, 7]),
         ('decreasing_slow', 11, 1000, 1, [10, 9, 8, 7]),
         ('remainder_fast', 3, 200, 2, [0, 1, 2, 0]),
         ('remainder_slow', 3, 1000, 1, [0, 1, 2, 0])]


class DeclarationLoopTests(unittest.TestCase):
    def test_actual_addresses_and_machine_sensitive_schedules(self):
        for name, qubits, runtime, parallel, indices in CASES:
            with self.subTest(name=name):
                source = parse_source(ROOT / f'{name}.sysprog')
                result = execute(source)
                self.assertEqual(result['peak_qubits'], qubits)
                self.assertEqual(result['final_time_ns'], runtime)
                self.assertEqual(result['service_peaks']['max_parallel_gates'], parallel)
                ops, _ = expand(source)
                self.assertEqual(len(ops), 4)
                self.assertTrue(all(op.kind == 'H' for op in ops))
                self.assertEqual(Counter(op.qubits for op in ops),
                                 Counter((('data', i),) for i in indices))
                if parallel == 2:
                    self.assertEqual(Counter(op.start for op in ops), Counter({0: 2, 100: 2}))

    def refuse(self, name, old, new, code):
        text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
        self.assertIn(old, text)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutation.sysprog'
            path.write_text(text.replace(old, new, 1), encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertEqual(caught.exception.info['code'], code)

    def test_old_last_trip_declarations_are_rejected(self):
        self.refuse('decreasing_fast', 'program[data: 11', 'program[data: 8', 'REGISTER_BOUNDS')
        self.refuse('remainder_fast', 'program[data: 3', 'program[data: 1', 'REGISTER_BOUNDS')

    def test_parallel_gate_capacity_is_required(self):
        self.refuse('remainder_fast', 'max_parallel_gates: 2 total',
                    'max_parallel_gates: 1 total', 'SERVICE_CAPACITY')

    def test_budget_and_same_qubit_exclusion(self):
        self.refuse('remainder_fast', 'runtime: 200 ns', 'runtime: 199 ns', 'PROGRAM_BUDGET')
        self.refuse('remainder_fast', '@100 ns  H  data[0]', '@0 ns  H  data[0]', 'QUBIT_BUSY')


if __name__ == '__main__':
    unittest.main()
