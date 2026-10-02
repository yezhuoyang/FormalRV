"""Entangled caller audit of actual preparation words and a resource-admitted gadget call."""
from dataclasses import replace
import math
from pathlib import Path
import random
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_encoder_phase import ROOT, CASES
from ftq_vm.test_encoder_role_transport import local
from ftq_vm.test_interleaved_preparation import live_prefix
from ftq_vm.test_physical_instrument_transport import replay, ZERO_RESET
from ftq_vm.test_reset_coverage import density
from scripts.program_sources import read_program


def index(caller, port, caller_wires, port_wires):
    return (sum(((caller >> i) & 1) << q for i, q in enumerate(caller_wires)) +
            sum(((port >> i) & 1) << q for i, q in enumerate(port_wires)))


def marginal(matrix, caller_wires, port_wires):
    return [[sum(matrix[index(a, p, caller_wires, port_wires)]
                        [index(b, p, caller_wires, port_wires)]
                 for p in range(1 << len(port_wires)))
             for b in range(1 << len(caller_wires))]
            for a in range(1 << len(caller_wires))]


def matrix_error(a, b):
    return max(abs(x - y) for ar, br in zip(a, b) for x, y in zip(ar, br))


def replay_prefix(ops, vector, ports):
    placed = [replace(op, qubits=tuple((reg, ports[q]) for reg, q in op.qubits))
              for op in live_prefix(ops)]
    return replay(placed, vector, {('c', 7): True})[-1]


class CallerFrameTests(unittest.TestCase):
    def test_real_call_counts_caller_storage_and_admits_local_contract(self):
        source = parse_source(ROOT / 'borrowed_caller.sysprog')
        self.assertIn('preparePhase', source.gadgets)
        result = execute(source)
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (3300, 5))
        text = read_program(ROOT / 'borrowed_caller.sysprog').replace('\r\n', '\n')
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'too_small.sysprog'
            path.write_text(text.replace('machine { qubits: 5 total',
                                         'machine { qubits: 4 total'), encoding='utf-8')
            with self.assertRaises(VMError):
                execute(parse_source(path))

    def test_all_preparation_words_preserve_entangled_caller_marginals(self):
        rng = random.Random(20260914)
        initial = {i: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for i in range(32)}
        incoming = density([initial], 5)
        prepared = density([{0: 1 / math.sqrt(2), 3: 1j / math.sqrt(2)}], 3)
        for name in [*(name for name, _ in CASES), 'split_allocations',
                     'interleaved_allocation', 'borrowed_caller']:
            source = parse_source(ROOT / (name + '.sysprog'))
            execute(source)  # Original machine/schedule; mathematical charts change no times.
            ops = sorted(expand(source)[0], key=lambda op: (op.start, op.order))
            for ports, caller in (([0, 1, 2], [3, 4]), ([2, 0, 4], [1, 3])):
                with self.subTest(profile=name, ports=ports):
                    before = marginal(incoming, caller, ports)
                    branches = replay_prefix(ops, initial, ports)
                    self.assertTrue(all(records == {('c', 7): True} for _, records in branches))
                    actual = density([v for v, _ in branches], 5)
                    expected = [[0j] * 32 for _ in range(32)]
                    for a in range(4):
                        for b in range(4):
                            for i in range(8):
                                for j in range(8):
                                    expected[index(a, i, caller, ports)][index(b, j, caller, ports)] = (
                                        before[a][b] * prepared[i][j])
                    self.assertLess(matrix_error(actual, expected), 1e-11)
                    self.assertLess(matrix_error(marginal(actual, caller, ports), before), 1e-11)
                    # This fixture actually tests off-diagonal caller coherence.
                    self.assertGreater(max(abs(before[a][b]) for a in range(4)
                                           for b in range(4) if a != b), 0.1)

    def test_wrong_port_erases_caller_coherence_even_though_trace_is_preserved(self):
        source = parse_source(ROOT / 'borrowed_caller.sysprog')
        ops = sorted(expand(source)[0], key=lambda op: (op.start, op.order))
        initial = {0: 1 / math.sqrt(2), 8: 1 / math.sqrt(2)}
        before = marginal(density([initial], 5), [3, 4], [0, 1, 2])
        good = density([v for v, _ in replay_prefix(ops, initial, [0, 1, 2])], 5)
        bad = density([v for v, _ in replay_prefix(ops, initial, [0, 1, 3])], 5)
        self.assertLess(matrix_error(marginal(good, [3, 4], [0, 1, 2]), before), 1e-12)
        self.assertGreater(matrix_error(marginal(bad, [3, 4], [0, 1, 2]), before), 0.4)
        self.assertAlmostEqual(sum(bad[i][i].real for i in range(32)), 1)

    def test_equivalent_local_kraus_families_lift_with_different_outcome_counts(self):
        initial = {0: 1 / math.sqrt(2), 3: 1j / math.sqrt(2)}  # Entangled two-qubit input.
        split = [[complex(x) / math.sqrt(2) for x in row] for row in ZERO_RESET[0]]
        first = density([local(initial, 0, k) for k in ZERO_RESET], 2)
        second = density([local(initial, 0, k) for k in (split, split, ZERO_RESET[1])], 2)
        self.assertLess(matrix_error(first, second), 1e-12)
        self.assertLess(matrix_error(marginal(first, [1], [0]),
                                     marginal(density([initial], 2), [1], [0])), 1e-12)


if __name__ == '__main__':
    unittest.main()
