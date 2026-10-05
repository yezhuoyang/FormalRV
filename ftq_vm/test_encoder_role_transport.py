"""Independent three-wire matrix/partial-trace audit of the physical role permutation."""
import random
import unittest

from scripts.vm_audits.audit_encoder_maintenance import gate


PERMUTATION = [1, 2, 0]


def permute(v):
    return {sum(((bits >> i) & 1) << j for i, j in enumerate(PERMUTATION)): a
            for bits, a in v.items()}


def local(v, q, matrix):
    result = {}
    for bits, amplitude in v.items():
        for new in (0, 1):
            target = (bits & ~(1 << q)) | (new << q)
            result[target] = result.get(target, 0j) + matrix[new][bits >> q & 1] * amplitude
    return result


def vector_error(a, b):
    return max(abs(a.get(i, 0) - b.get(i, 0)) for i in range(8))


def reduce_check(v, check_low):
    def index(data, check):
        return 2 * data + check if check_low else data + 4 * check
    return [[sum(v.get(index(i, b), 0) * complex(v.get(index(j, b), 0)).conjugate()
                 for b in (0, 1)) for j in range(4)] for i in range(4)]


class EncoderRoleTransportTests(unittest.TestCase):
    def setUp(self):
        rng = random.Random(72491)
        self.v = {i: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for i in range(8)}

    def test_arbitrary_local_matrices_keep_exact_phase(self):
        matrices = [
            [[1, 0], [0, 0]],                 # One retained Z outcome / reset term.
            [[0, 1], [0, 0]],                 # The other reset Kraus term.
            [[0, 0], [0, 1]],                 # The other retained Z outcome.
            [[1j, 2 - 3j], [-4j, 0.5 + 1j]], # General, nonunitary and non-Hermitian.
        ]
        for q in range(3):
            for matrix in matrices:
                self.assertLess(vector_error(permute(local(self.v, q, matrix)),
                    local(permute(self.v), PERMUTATION[q], matrix)), 1e-12)

    def test_addressed_cnot_and_wrong_control(self):
        expected = permute(gate(self.v, 'CNOT', [0, 1]))
        actual = gate(permute(self.v), 'CNOT', [1, 2])
        wrong = gate(permute(self.v), 'CNOT', [2, 1])
        self.assertLess(vector_error(expected, actual), 1e-12)
        self.assertGreater(vector_error(expected, wrong), 0.1)

    def test_partial_trace_retains_correlations_and_correct_port(self):
        original = reduce_check(self.v, False)
        renamed = reduce_check(permute(self.v), True)
        wrong_port = reduce_check(self.v, True)
        self.assertLess(max(abs(original[i][j] - renamed[i][j])
                            for i in range(4) for j in range(4)), 1e-12)
        self.assertGreater(max(abs(original[i][j] - wrong_port[i][j])
                               for i in range(4) for j in range(4)), 0.1)


if __name__ == '__main__':
    unittest.main()
