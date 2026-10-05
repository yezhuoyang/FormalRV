"""Replay actual compiled traces, comparing every record-indexed density after each step.

Reset/retirement Kraus outcomes are unobserved. Measurement outcomes, including zero-weight
ones, remain public records. The original schedules are separately admitted by the resource VM.
"""
from dataclasses import replace
import math
import random
import unittest

from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_encoder_phase import CASES
from ftq_vm.test_encoder_role_transport import PERMUTATION, local, permute
from scripts.vm_audits.audit_encoder_maintenance import ROOT, gate


ZERO_RESET = [[[1, 0], [0, 0]], [[0, 1], [0, 0]]]
Z_MEASURE = [[[1, 0], [0, 0]], [[0, 0], [0, 1]]]


def densities(branches):
    result = {}
    for vector, records in branches:
        key = tuple(sorted(records.items()))
        matrix = result.setdefault(key, [[0j] * 8 for _ in range(8)])
        for i in range(8):
            for j in range(8):
                matrix[i][j] += vector.get(i, 0j) * vector.get(j, 0j).conjugate()
    return result


def replay(ops, initial, initial_records=None):
    branches = [(initial, dict(initial_records or {}))]
    history = [branches]
    for op in ops:
        wires = [q for reg, q in op.qubits]
        assert all(reg == 'ancilla' for reg, _ in op.qubits)
        if op.kind in ('H', 'S', 'Sdg', 'X', 'CNOT'):
            branches = [(gate(v, op.kind, wires), records) for v, records in branches]
        elif op.kind in ('request_ancilla', 'release_ancilla'):
            for q in wires:
                branches = [(local(v, q, k), dict(records)) for v, records in branches
                            for k in ZERO_RESET]
        elif op.kind == 'measure':
            assert op.arg == 'Z' and len(wires) == len(op.writes) == 1
            branches = [(local(v, wires[0], k), {**records, op.writes[0]: bool(bit)})
                        for v, records in branches for bit, k in enumerate(Z_MEASURE)]
        elif op.kind == 'decode_syndrome':
            assert all(key in records for _, records in branches for key in op.reads)
        elif op.kind != 'route':
            raise AssertionError(f'Unsupported quantum leaf {op.kind}')
        history.append(branches)
    return history


def moved(ops):
    return [replace(op, qubits=tuple((reg, PERMUTATION[q]) for reg, q in op.qubits))
            for op in ops]


def error(left, right):
    if set(left) != set(right):
        return float('inf')
    return max(abs(left[key][i][j] - right[key][i][j])
               for key in left for i in range(8) for j in range(8))


class PhysicalInstrumentTransportTests(unittest.TestCase):
    def setUp(self):
        rng = random.Random(20260910)
        vector = {i: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for i in range(8)}
        magnitude = sum(abs(a) ** 2 for a in vector.values()) ** 0.5
        self.initial = {i: a / magnitude for i, a in vector.items()}

    def load(self, name):
        source = parse_source(ROOT / 'FormalRV/Examples/EncoderPhase' / (name + '.sysprog'))
        ops, _ = expand(source)
        return source, sorted(ops, key=lambda op: (op.start, op.order))

    def test_every_physical_step_and_machine_variant(self):
        for name, runtime in CASES:
            with self.subTest(profile=name):
                source, ops = self.load(name)
                admitted = execute(source)
                self.assertEqual((admitted['final_time_ns'], admitted['peak_qubits']), (runtime, 3))
                physical = replay(ops, self.initial)
                canonical = replay(moved(ops), permute(self.initial))
                self.assertEqual(len(physical), 14)  # Every one of the 13 input operations.
                for original, renamed in zip(physical, canonical):
                    expected = densities([(permute(v), r) for v, r in original])
                    actual = densities(renamed)
                    self.assertLess(error(expected, actual), 1e-12)
                    self.assertAlmostEqual(sum(m[i][i].real for m in actual.values()
                                               for i in range(8)), 1)
                final = densities(canonical[-1])
                self.assertEqual(set(final), {((('syndrome', 0), False),),
                                              ((('syndrome', 0), True),)})
                true_branch = final[((('syndrome', 0), True),)]
                self.assertLess(max(abs(x) for row in true_branch for x in row), 1e-12)

    def test_wrong_reset_port_detected_before_final_discard(self):
        _, ops = self.load('baseline')
        correct = replay(moved(ops), permute(self.initial))
        bad = moved(ops)
        bad[0] = replace(bad[0], qubits=ops[0].qubits)
        incorrect = replay(bad, permute(self.initial))
        self.assertGreater(error(densities(correct[1]), densities(incorrect[1])), 0.01)

    def test_actual_live_output_matches_source_y_preparation(self):
        target = densities([({0: 1 / math.sqrt(2), 3: 1j / math.sqrt(2)}, {})])
        for name, _ in CASES:
            with self.subTest(profile=name):
                _, ops = self.load(name)
                live = replay(ops, self.initial)[9]
                self.assertLess(error(densities(live), target), 1e-12)
                self.assertEqual(ops[9].kind, 'release_ancilla')
                self.assertEqual(ops[9].qubits, (('ancilla', 0), ('ancilla', 1)))
                wrong = [replace(op, kind='Sdg') if op.kind == 'S' else op for op in ops]
                self.assertGreater(error(densities(replay(wrong, self.initial)[9]), target), 0.9)

    def test_record_namespace_cannot_be_erased_by_quantum_equality(self):
        _, ops = self.load('baseline')
        wrong = [replace(op, writes=(('c', 0),)) if op.kind == 'measure' else op for op in ops]
        with self.assertRaises(AssertionError):
            replay(wrong, self.initial)  # Decoder must read the actual syndrome record.

    def test_complete_output_retains_input_mass_and_unrelated_records(self):
        incoming = {('c', 0): True, ('syndrome', 0): True, ('syndrome', 7): True}
        for name, runtime in CASES:
            source, ops = self.load(name)
            self.assertEqual(execute(source)['final_time_ns'], runtime)
            for mass in (0, 1, 3.75):
                with self.subTest(profile=name, mass=mass):
                    initial = {i: math.sqrt(mass) * a for i, a in self.initial.items()}
                    actual = densities(replay(ops, initial, incoming)[-1])
                    expected = densities([
                        ({0: math.sqrt(mass)}, {**incoming, ('syndrome', 0): False}),
                        ({}, {**incoming, ('syndrome', 0): True}),
                    ])
                    self.assertLess(error(actual, expected), 1e-12)
                    self.assertEqual(len(actual), 2)  # Retain the impossible branch too.


if __name__ == '__main__':
    unittest.main()
