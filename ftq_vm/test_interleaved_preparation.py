"""Audit mixed reset/gate normalization against actual quantum replay and original resources."""
from dataclasses import replace
from itertools import takewhile
import random
import unittest

from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_encoder_phase import ROOT, CASES
from ftq_vm.test_physical_instrument_transport import densities, error, replay


GATES = ('H', 'S', 'Sdg', 'X', 'CNOT')


def live_prefix(ops):
    return list(takewhile(lambda op: op.kind in (*GATES, 'request_ancilla', 'route'), ops))


def grouped_quantum_prefix(ops):
    future_preparations = set()
    for op in reversed(ops):
        if op.kind == 'request_ancilla':
            future_preparations.update(op.qubits)
        elif op.kind in GATES:
            if future_preparations.intersection(op.qubits):
                raise ValueError('A preparation would cross an overlapping gate')
        elif op.kind != 'route':
            raise ValueError('Unsupported live instruction')
    return ([op for op in ops if op.kind == 'request_ancilla'] +
            [op for op in ops if op.kind != 'request_ancilla'])


class InterleavedPreparationTests(unittest.TestCase):
    def load(self, name):
        source = parse_source(ROOT / (name + '.sysprog'))
        return source, sorted(expand(source)[0], key=lambda op: (op.start, op.order))

    def test_original_interleaved_schedule_has_the_expected_resources(self):
        source, ops = self.load('interleaved_allocation')
        result = execute(source)
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (3300, 3))
        self.assertEqual([op.kind for op in ops[:4]], ['request_ancilla', 'H', 'S', 'request_ancilla'])
        self.assertEqual(ops[3].start, 1100)
        self.assertEqual(ops[6].start, 2100)  # Routing waits for actual preparation completion.

    def test_disjoint_grouping_preserves_arbitrary_input_mass_and_correlations(self):
        rng = random.Random(20260911)
        inputs = [{i: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for i in range(8)}
                  for _ in range(4)]
        for name, runtime in [*CASES, ('split_allocations', 3100), ('interleaved_allocation', 3300)]:
            source, ops = self.load(name)
            self.assertEqual(execute(source)['final_time_ns'], runtime)
            live = live_prefix(ops)
            grouped = grouped_quantum_prefix(live)
            for vector in inputs:
                original = densities(replay(live, vector, {('c', 1): True})[-1])
                normalized = densities(replay(grouped, vector, {('c', 1): True})[-1])
                self.assertLess(error(original, normalized), 1e-12)
            if name == 'interleaved_allocation':
                self.assertNotEqual(live, grouped)

    def test_overlapping_preparation_is_rejected_and_changes_the_state(self):
        _, ops = self.load('interleaved_allocation')
        gate = ops[1]
        reset = replace(ops[3], qubits=(('ancilla', 0),))
        with self.assertRaises(ValueError):
            grouped_quantum_prefix([gate, reset])
        original = densities(replay([gate, reset], {0: 1})[-1])
        incorrect = densities(replay([reset, gate], {0: 1})[-1])
        self.assertGreater(error(original, incorrect), 0.4)


if __name__ == '__main__':
    unittest.main()
