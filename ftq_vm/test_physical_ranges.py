"""Production compiler allocation outputs, independently checked against hand calculations."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/PhysicalRanges'
CASES = [('empty', 0, 0, 0), ('single', 1, 1000, 1),
         ('fast', 4, 1000, 4), ('slow', 4, 2000, 2)]


class PhysicalRangeTests(unittest.TestCase):
    def test_split_factory_workspace_return(self):
        source = parse_source(ROOT / 'split_factory.sysprog')
        result = execute(source)
        self.assertEqual(result['peak_qubits'], 6)
        self.assertEqual(result['final_time_ns'], 6000)
        self.assertEqual(result['operations'], 5)
        self.assertEqual(result['service_peaks']['factories'], 1)
        self.assertEqual(result['service_peaks']['ancilla_bandwidth'], 1)
        ops, _ = expand(source)
        releases = [op for op in ops if op.kind == 'release_ancilla']
        self.assertEqual(sorted(len(op.qubits) for op in releases), [1, 2, 3])
        self.assertTrue(all(op.start == 6000 for op in releases))
        retired = [q for op in releases for q in op.qubits]
        self.assertEqual(set(retired), {('ancilla', i) for i in (0, 1, 2, 7, 8, 9)})
        self.assertEqual(len(retired), len(set(retired)))

    def test_split_factory_cannot_omit_workspace_release_or_capacity(self):
        self.refuse('  @6000 ns  release_ancilla  count=3  ancilla[7:9]\n', '',
                    'ANCILLA_LEAK', 'split_factory')
        self.refuse('factories: 1 total', 'factories: 0 total',
                    'SERVICE_CAPACITY', 'split_factory')

    def test_compiler_outputs_and_exact_retirement(self):
        for name, count, runtime, bandwidth in CASES:
            with self.subTest(machine=name):
                source = parse_source(ROOT / f'{name}.sysprog')
                result = execute(source)
                self.assertEqual(result['operations'], 2 if count else 0)
                self.assertEqual(result['peak_qubits'], count)
                self.assertEqual(result['final_time_ns'], runtime)
                self.assertEqual(result['service_peaks']['ancilla_bandwidth'], bandwidth)
                ops, _ = expand(source)
                if count:
                    self.assertEqual(ops[0].kind, 'request_ancilla')
                    self.assertEqual(ops[1].kind, 'release_ancilla')
                    self.assertEqual(ops[0].qubits, tuple(('ancilla', i) for i in range(count)))
                    self.assertEqual(ops[0].qubits, ops[1].qubits)
                    self.assertEqual(ops[1].start, runtime)

    def refuse(self, old, new, expected, name='fast', also=()):
        text = read_program(ROOT / f'{name}.sysprog').replace('\r\n', '\n')
        self.assertIn(old, text)
        text = text.replace(old, new, 1)
        for before, after in also:
            self.assertIn(before, text)
            text = text.replace(before, after, 1)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutation.sysprog'
            path.write_text(text, encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertEqual(caught.exception.info['code'], expected)

    def test_shared_bandwidth_is_size_over_duration(self):
        self.refuse('ancilla_bandwidth: 4 qubits/us', 'ancilla_bandwidth: 3 qubits/us',
                    'SERVICE_CAPACITY')
        self.refuse('ancilla_bandwidth: 2 qubits/us', 'ancilla_bandwidth: 1 qubits/us',
                    'SERVICE_CAPACITY', 'slow')

    def test_readiness_and_release(self):
        self.refuse('@1000 ns  release_ancilla', '@999 ns  release_ancilla', 'QUBIT_BUSY')
        self.refuse('  @1000 ns  release_ancilla  count=4  ancilla[0:3]\n', '', 'ANCILLA_LEAK')

    def test_space_and_budget(self):
        self.refuse('qubits: 4 total', 'qubits: 3 total', 'QUBIT_CAPACITY')
        self.refuse('runtime: 1000 ns', 'runtime: 999 ns', 'PROGRAM_BUDGET')

    def test_shape_and_declaration(self):
        self.refuse('count=4  ancilla[0:3]', 'count=4  ancilla[0:2]', 'ALLOCATION_SHAPE')
        self.refuse('count=4  ancilla[0:3]', 'count=4  ancilla[1:0]', 'EMPTY_RANGE')
        self.refuse('program[data: 0, ancilla: 4', 'program[data: 0, ancilla: 3',
                    'REGISTER_BOUNDS')


if __name__ == '__main__':
    unittest.main()
