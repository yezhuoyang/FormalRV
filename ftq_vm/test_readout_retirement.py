"""Independent small-matrix audit of outcome-preserving, disjoint retirement.

Retirement sums hidden reset Kraus outcomes; readout keeps public outcomes separate.
These channel checks do not authorize moving the original instruction timestamps.
"""
import math
import unittest

from ftq_vm.test_encoder_role_transport import local
from ftq_vm.test_physical_instrument_transport import ZERO_RESET, densities, error


def retire(branches, wires):
    for q in wires:
        branches = [(local(v, q, k), dict(records)) for v, records in branches
                    for k in ZERO_RESET]
    return branches


def readout(branches, q, observable):
    projectors = [
        [[((1 if i == j else 0) + sign * observable[i][j]) / 2
          for j in range(2)] for i in range(2)]
        for sign in (1, -1)
    ]
    return [(local(v, q, k), {**records, ('syndrome', 0): bool(bit)})
            for v, records in branches for bit, k in enumerate(projectors)]


class ReadoutRetirementTests(unittest.TestCase):
    def test_disjoint_retirement_preserves_each_x_y_z_outcome_on_entangled_inputs(self):
        observables = ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])
        vectors = ({0: 1 / math.sqrt(2), 7: 1j / math.sqrt(2)},
                   {i: complex(i - 3, 2 * i - 5) / 7 for i in range(8)})
        for observable in observables:
            for vector in vectors:
                for measured in range(3):
                    retired = [q for q in range(3) if q != measured]
                    initial = [(vector, {('c', 1): True})]
                    left = readout(retire(initial, retired), measured, observable)
                    right = retire(readout(initial, measured, observable), retired)
                    self.assertLess(error(densities(left), densities(right)), 1e-12)

    def test_overlapping_retirement_changes_public_outcome_despite_same_final_density(self):
        initial = [({1: 1}, {})]  # Qubit zero is |1>.
        z = [[1, 0], [0, -1]]
        before = densities(readout(retire(initial, [0]), 0, z))
        after = densities(retire(readout(initial, 0, z), [0]))
        self.assertGreater(error(before, after), 0.9)
        total = lambda branches: [[sum(m[i][j] for m in branches.values())
                                   for j in range(8)] for i in range(8)]
        self.assertEqual(total(before), total(after))


if __name__ == '__main__':
    unittest.main()
