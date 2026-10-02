"""Compare opaque complete-output contracts with actual instructions, retaining zero outcomes."""
from pathlib import Path
import math
import unittest

from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_physical_instrument_transport import replay


FIXTURE = Path(__file__).resolve().parents[1] / (
    'FormalRV/Examples/EncoderPhase/parallel_calls.sysprog')


def density(vector):
    return {(i, j): x * y.conjugate() for i, x in vector.items() for j, y in vector.items()}


def reset_density(rho, wires):
    mask = sum(1 << q for q in wires)
    result = {}
    for (i, j), value in rho.items():
        if i & mask == j & mask:
            key = (i & ~mask, j & ~mask)
            result[key] = result.get(key, 0j) + value
    return result


def summary(branches, wires, destination):
    result = {}
    for records, rho in branches.items():
        for bit in (False, True):
            key = tuple(sorted({**dict(records), destination: bit}.items()))
            result[key] = {} if bit else reset_density(rho, wires)
    return result


def actual_density(ops, vector, initial_records):
    branches = [(vector, initial_records)]
    for op in ops:
        grouped = {}
        for vector, records in branches:
            for vector, records in replay([op], vector, records)[-1]:
                key = tuple(sorted(records.items()))
                group = grouped.setdefault(key, [])
                if sum(abs(x) ** 2 for x in vector.values()) > 1e-25:
                    group.append(vector)
        # Coalesce only zero Kraus vectors. Keep a representative for each public outcome.
        branches = [(vector, dict(records)) for records, vectors in grouped.items()
                    for vector in (vectors or [{}])]
    result = {}
    for vector, records in branches:
        rho = result.setdefault(tuple(sorted(records.items())), {})
        for ij, value in density(vector).items():
            rho[ij] = rho.get(ij, 0j) + value
    return result


class OpaqueCallSummaryTests(unittest.TestCase):
    def setUp(self):
        source = parse_source(FIXTURE)
        admitted = execute(source)
        self.assertEqual((admitted['final_time_ns'], admitted['peak_qubits']), (3300, 8))
        self.ops, _ = expand(source)
        # Coherent data, entangled with both private gadget arenas and an untouched spectator.
        self.vector = {0: .5, (1 << 8) | (1 << 2): .5j,
                       (1 << 9) | (1 << 5): -.5, (1 << 0) | (1 << 8): .5}
        self.records = {('c', 7): True, ('syndrome', 8): True}

    def test_opaque_composition_matches_full_scheduled_density(self):
        for mass in (0, 1, 2.75):
            with self.subTest(mass=mass):
                vector = {i: math.sqrt(mass) * x for i, x in self.vector.items()}
                expected = {tuple(sorted(self.records.items())): density(vector)}
                expected = summary(expected, [2, 3, 4], ('syndrome', 0))
                expected = summary(expected, [5, 6, 7], ('syndrome', 1))
                for ops in (self.ops, sorted(self.ops, key=lambda op: (op.start, op.order))):
                    actual = actual_density(ops, vector, self.records)
                    self.assertEqual(set(actual), set(expected))
                    self.assertEqual(len(actual), 4)
                    for records, rho in actual.items():
                        self.assertTrue(dict(records)[('c', 7)])
                        self.assertTrue(dict(records)[('syndrome', 8)])
                        for ij in set(rho) | set(expected[records]):
                            self.assertAlmostEqual(rho.get(ij, 0), expected[records].get(ij, 0))
                        weight = sum(x.real for (i, j), x in rho.items() if i == j)
                        expected_mass = 0 if any(dict(records)[('syndrome', k)]
                                                for k in (0, 1)) else mass
                        self.assertAlmostEqual(weight, expected_mass)

    def test_wrong_return_port_or_missing_retirement_changes_contract(self):
        incoming = {tuple(sorted(self.records.items())): density(self.vector)}
        first = summary(incoming, [2, 3, 4], ('syndrome', 0))
        correct = summary(first, [5, 6, 7], ('syndrome', 1))
        wrong_record = summary(first, [5, 6, 7], ('syndrome', 0))
        self.assertNotEqual(set(correct), set(wrong_record))
        wrong_arena = summary(first, [6, 7], ('syndrome', 1))
        discrepancy = max(abs(correct[key].get(ij, 0) - wrong_arena[key].get(ij, 0))
                          for key in correct for ij in set(correct[key]) | set(wrong_arena[key]))
        self.assertGreater(discrepancy, .2)


if __name__ == '__main__':
    unittest.main()
