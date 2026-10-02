"""Independent dense-channel checks of reset fusion on entangled mixed input states."""
import random
import unittest


def mixed(size, seed):
    rng = random.Random(seed)
    vectors = [[complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(size)]
               for _ in range(2)]
    return [[sum(v[i] * v[j].conjugate() for v in vectors) for j in range(size)]
            for i in range(size)]


def reset(rho, coordinates, ket):
    inverse = {pair: i for i, pair in enumerate(coordinates)}
    assert len(inverse) == len(coordinates)
    return [[sum(rho[inverse[s, old]][inverse[t, old]] for old in range(len(ket))) *
             ket[a] * ket[b].conjugate() for t, b in coordinates] for s, a in coordinates]


def error(a, b):
    return max(abs(x - y) for ar, br in zip(a, b) for x, y in zip(ar, br))


class ResetCompositionTests(unittest.TestCase):
    def test_fusion_retains_an_entangled_spectator(self):
        rho = mixed(12, 3101)
        # Original tensor order ((spectator, A), B). The spectator has dimension 3.
        triples = [(s, a, b) for s in range(3) for a in range(2) for b in range(2)]
        alpha = [1 + 2j, -0.3j]
        beta = [0.7 - 1j, 2j]
        first = reset(rho, [(2 * s + b, a) for s, a, b in triples], alpha)
        sequential = reset(first, [(2 * s + a, b) for s, a, b in triples], beta)
        joint = reset(rho, [(s, 2 * a + b) for s, a, b in triples],
                      [a * b for a in alpha for b in beta])
        self.assertLess(error(sequential, joint), 1e-10)
        # Cross-spectator coherences survive; the theorem does not assume factorization.
        self.assertGreater(abs(joint[0][4]), 1)
        omitted_first = reset(rho, [(2 * s + a, b) for s, a, b in triples], beta)
        self.assertGreater(error(omitted_first, joint), 1)

    def test_both_sides_reset_retains_input_trace(self):
        rho = mixed(6, 3102)
        alpha = [0.5 + 1j, -2j, 1.3]
        beta = [1 - 1j, 2 + 0.5j]
        pairs = [(a, b) for a in range(3) for b in range(2)]
        first = reset(rho, [(b, a) for a, b in pairs], alpha)
        result = reset(first, pairs, beta)
        total = sum(rho[i][i] for i in range(6))
        ket = [alpha[a] * beta[b] for a, b in pairs]
        expected = [[total * a * b.conjugate() for b in ket] for a in ket]
        self.assertLess(error(result, expected), 1e-10)
        # Normalizing the input implicitly would lose its branch weight.
        wrong = [[a * b.conjugate() for b in ket] for a in ket]
        self.assertGreater(error(result, wrong), 1)


if __name__ == '__main__':
    unittest.main()
