"""Text-driven audit of a changed allocation partition and its live quantum boundary."""
from itertools import takewhile
import math
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_physical_instrument_transport import densities, error, replay
from scripts.program_sources import read_program


ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/EncoderPhase'


def boundary(ops):
    initial = list(takewhile(lambda op: op.kind == 'request_ancilla', ops))
    word = list(takewhile(lambda op: op.kind in ('H', 'S', 'Sdg', 'X', 'CNOT', 'route'),
                         ops[len(initial):]))
    return initial, word, ops[len(initial) + len(word):]


class PreparationPlanTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'plan.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), sorted(expand(source)[0], key=lambda op: (op.start, op.order))

    def test_changed_allocation_partition_changes_inferred_boundary(self):
        target = densities([({0: 1 / math.sqrt(2), 3: 1j / math.sqrt(2)}, {})])
        for name, count, cut in [('baseline', 2, 9), ('split_allocations', 3, 10)]:
            result, ops = self.run_text(read_program(ROOT / (name + '.sysprog')).replace('\r\n', '\n'))
            initial, word, continuation = boundary(ops)
            self.assertEqual(len(initial), count)
            self.assertEqual(len(initial) + len(word), cut)
            self.assertEqual(initial + word + continuation, ops)
            self.assertEqual(continuation[0].kind, 'release_ancilla')
            self.assertEqual((result['final_time_ns'], result['peak_qubits']), (3100, 3))
            self.assertLess(error(densities(replay(ops, {7: 1})[cut]), target), 1e-12)

    def test_three_parallel_requests_require_three_qubits_per_microsecond(self):
        text = read_program(ROOT / 'split_allocations.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('ancilla_bandwidth: 3 qubits/us',
                                       'ancilla_bandwidth: 2 qubits/us'))
        self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')

    def test_lower_bandwidth_requires_a_different_schedule(self):
        text = read_program(ROOT / 'split_allocations.sysprog').replace('\r\n', '\n')
        text = text.replace('ancilla_bandwidth: 3 qubits/us', 'ancilla_bandwidth: 2 qubits/us')
        text = text.replace('runtime: 3100 ns', 'runtime: 3200 ns')
        text = text.replace('@0 ns  request_ancilla  count=1  ancilla[2]',
                            '@1000 ns  request_ancilla  count=1  ancilla[2]')
        for old, new in [(2900, 3000), (2800, 2900), (2600, 2700), (2400, 2500), (1900, 2000)]:
            text = text.replace(f'@{old} ns', f'@{new} ns')
        result, ops = self.run_text(text)
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (3200, 3))
        # Delaying the third request preserves the quantum result but costs 100 ns.
        final = densities(replay(ops, {7: 1})[-1])
        expected = densities([({0: 1}, {('syndrome', 0): False}),
                              ({}, {('syndrome', 0): True})])
        self.assertLess(error(final, expected), 1e-12)

    def test_missing_allocation_cannot_be_supplied_by_a_gate_word_proof(self):
        text = read_program(ROOT / 'split_allocations.sysprog').replace('\r\n', '\n')
        text = text.replace('  @0 ns  request_ancilla  count=1  ancilla[1]\n', '')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'USE_BEFORE_ALLOCATION')
        original = expand(parse_source(ROOT / 'split_allocations.sysprog'))[0]
        missing = [op for op in original if not
                   (op.kind == 'request_ancilla' and op.qubits == (('ancilla', 1),))]
        initial, word, _ = boundary(missing)
        self.assertEqual(word, boundary(original)[1])  # The signed gate-word check is unchanged.
        actual = densities(replay(missing, {2: 1})[len(initial) + len(word)])
        expected = densities([({0: 1 / math.sqrt(2), 3: 1j / math.sqrt(2)}, {})])
        self.assertGreater(error(actual, expected), 0.4)


if __name__ == '__main__':
    unittest.main()
