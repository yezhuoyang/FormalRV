"""Independent audit of all supported disjoint native quantum operation families."""
from dataclasses import replace
import random
import unittest

from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_encoder_phase import ROOT
from ftq_vm.test_physical_instrument_transport import replay
from ftq_vm.test_complete_caller import recorded_density
from ftq_vm.test_caller_frame import matrix_error
from ftq_vm.test_shared_gadgets import parallel_source
from scripts.program_sources import read_program


def candidates(ops, base, record):
    """Use actual parsed operation objects; quantum audits do not admit their synthetic times."""
    templates = {op.kind: op for op in ops}
    first = (('ancilla', base),)
    pair = first + (('ancilla', base + 1),)
    return ([replace(templates['H'], kind=kind, qubits=first)
             for kind in ('H', 'S', 'Sdg', 'X')]
            + [replace(templates['CNOT'], qubits=pair),
               replace(templates['CNOT'], qubits=pair[::-1]),
               replace(templates['request_ancilla'], qubits=pair, arg=2),
               replace(templates['release_ancilla'], qubits=pair, arg=2),
               replace(templates['measure'], qubits=first, writes=(('syndrome', record),)),
               replace(templates['route'], qubits=pair),
               replace(templates['decode_syndrome'], reads=(('syndrome', 7),))])


class NativePairTests(unittest.TestCase):
    def setUp(self):
        source = parse_source(ROOT / 'parallel_calls.sysprog')
        self.ops = expand(source)[0]
        rng = random.Random(20260911)
        vector = {i: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for i in range(16)}
        magnitude = sum(abs(a) ** 2 for a in vector.values()) ** 0.5
        self.initial = {i: a / magnitude for i, a in vector.items()}
        self.records = {('c', 9): True, ('syndrome', 7): False}

    def result(self, ops, initial=None):
        return recorded_density(replay(ops, self.initial if initial is None else initial,
                                       self.records)[-1], 4)

    def test_every_disjoint_pair_on_entangled_input(self):
        count = 0
        for left in candidates(self.ops, 0, 0):
            for right in candidates(self.ops, 2, 1):
                with self.subTest(left=left.kind, right=right.kind):
                    forward, backward = self.result([left, right]), self.result([right, left])
                    self.assertEqual(set(forward), set(backward))
                    for records in forward:
                        self.assertLess(matrix_error(forward[records], backward[records]), 1e-12)
                    count += 1
        self.assertEqual(count, 121)

    def test_shared_wire_can_change_quantum_output(self):
        cases = candidates(self.ops, 0, 0)
        h = next(op for op in cases if op.kind == 'H')
        reset = next(op for op in cases if op.kind == 'request_ancilla')
        forward, backward = self.result([h, reset], {0: 1}), self.result([reset, h], {0: 1})
        key = next(iter(forward))
        self.assertGreater(matrix_error(forward[key], backward[key]), 0.4)

    def test_shared_record_changes_record_indexed_output(self):
        left = next(op for op in candidates(self.ops, 0, 0) if op.kind == 'measure')
        right = next(op for op in candidates(self.ops, 2, 0) if op.kind == 'measure')
        forward, backward = self.result([left, right], {1: 1}), self.result([right, left], {1: 1})
        self.assertEqual(set(forward), set(backward))  # Impossible public outcomes remain present.
        self.assertGreater(max(matrix_error(forward[key], backward[key]) for key in forward), 0.9)

    def test_persisted_call_fixture_matches_audited_generator(self):
        # The persisted fixture has its own descriptive first-line comment.
        self.assertEqual(read_program(ROOT / 'parallel_calls.sysprog').replace('\r\n', '\n').splitlines()[1:],
                         parallel_source().splitlines()[1:])
        result = execute(parse_source(ROOT / 'parallel_calls.sysprog'))
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (3300, 8))


if __name__ == '__main__':
    unittest.main()
