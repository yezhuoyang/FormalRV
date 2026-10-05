"""Independent quantum controls for the encoder/maintenance proof boundary."""
import math
import unittest

from scripts.vm_audits.audit_encoder_maintenance import audit, gate, split


class EncoderMaintenanceQuantumTests(unittest.TestCase):
    def test_actual_listings_and_fault_controls(self):
        result = audit()
        self.assertEqual(len(result['cases']), 4)
        for case in result['cases']:
            self.assertAlmostEqual(case['quantum']['trace'], 1)
            self.assertEqual(case['quantum']['syndrome_one_probability'], 0)

    def test_reset_commutation_on_entangled_input(self):
        # Wire 2 is entangled with encoder wire 0; a product-input argument is insufficient.
        initial = [{0: 1 / math.sqrt(2), 5: 1 / math.sqrt(2)}]
        word = [('H', [0]), ('S', [0]), ('CNOT', [0, 1]), ('X', [1]), ('Sdg', [1])]

        def encode(branches):
            for name, wires in word:
                branches = [gate(v, name, wires) for v in branches]
            return branches

        def reset(branches, q):
            return [part for v in branches for _, part in split(v, q, True)]

        def matrix(branches):
            return [[sum(v.get(i, 0) * complex(v.get(j, 0)).conjugate() for v in branches)
                     for j in range(8)] for i in range(8)]

        def error(left, right):
            a, b = matrix(left), matrix(right)
            return max(abs(a[i][j] - b[i][j]) for i in range(8) for j in range(8))

        self.assertLess(error(encode(reset(initial, 2)), reset(encode(initial), 2)), 1e-12)
        # The operand exclusion is essential: resetting an encoder wire cannot be moved freely.
        self.assertGreater(error(encode(reset(initial, 0)), reset(encode(initial), 0)), 0.1)


if __name__ == '__main__':
    unittest.main()
