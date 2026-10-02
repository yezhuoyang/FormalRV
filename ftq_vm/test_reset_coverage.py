"""Independent full-arena reset audits and size-sensitive preparation admission."""
from pathlib import Path
import random
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_encoder_phase import ROOT
from ftq_vm.test_encoder_role_transport import local
from ftq_vm.test_physical_instrument_transport import ZERO_RESET
from scripts.program_sources import read_program


def reset_vectors(vectors, wires):
    for wire in wires:
        vectors = [local(vector, wire, kraus) for vector in vectors for kraus in ZERO_RESET]
        vectors = [vector for vector in vectors if any(vector.values())]
    return vectors


def density(vectors, width):
    result = [[0j] * (1 << width) for _ in range(1 << width)]
    for vector in vectors:
        for i, a in vector.items():
            for j, b in vector.items():
                result[i][j] += a * b.conjugate()
    return result


def reset_matrix(matrix, wires):
    """Apply the same independently padded Kraus matrices to general complex operators."""
    size = len(matrix)
    for wire in wires:
        result = [[0j] * size for _ in range(size)]
        for kraus in ZERO_RESET:
            columns = [local({i: 1}, wire, kraus) for i in range(size)]
            for i in range(size):
                for j in range(size):
                    for a, x in columns[i].items():
                        for b, y in columns[j].items():
                            result[a][b] += x * matrix[i][j] * complex(y).conjugate()
        matrix = result
    return matrix


def fixture(width, latency, bandwidth):
    # Only the explicit machine declaration is reused. This is a generated audit input,
    # not an OCaml compiler output or an optimal-scheduling claim.
    machine = next(line for line in read_program(ROOT / 'baseline.sysprog').replace('\r\n', '\n').splitlines()
                   if line.startswith('machine '))
    machine = machine.replace('qubits: 3 total', f'qubits: {width} total')
    machine = machine.replace('reset_ns: 1000 ns', f'reset_ns: {latency} ns')
    machine = machine.replace('ancilla_bandwidth: 14 qubits/us',
                              f'ancilla_bandwidth: {bandwidth} qubits/us')
    wires = f'ancilla[0:{width - 1}]' if width > 1 else 'ancilla[0]'
    return (f'{machine}\nspec program:\n'
            f'  resource {{ qubits: {width} total, runtime: {latency} ns }}\n'
            f'program[data: 0, ancilla: {width}, c: 0, syndrome: 0]:\n'
            f'  @0 ns request_ancilla count={width} {wires}\n'
            f'  @{latency} ns release_ancilla count={width} {wires}\n')


class ResetCoverageTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'coverage.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            return execute(source), expand(source)[0]

    def test_every_order_and_repetition_preserves_original_input_mass(self):
        rng = random.Random(20260912)
        for width in range(7):
            vector = {i: complex(rng.uniform(-1, 1), rng.uniform(-1, 1))
                      for i in range(1 << width)}
            mass = sum(abs(a) ** 2 for a in vector.values())
            shuffled = list(range(width))
            rng.shuffle(shuffled)
            for wires in (list(range(width)), list(reversed(range(width))), shuffled * 2):
                with self.subTest(width=width, wires=wires):
                    actual = density(reset_vectors([vector], wires), width)
                    self.assertAlmostEqual(actual[0][0].real, mass)
                    self.assertLess(max(abs(actual[i][j]) for i in range(1 << width)
                                        for j in range(1 << width) if i or j) if width else 0,
                                    1e-12)

    def test_each_missing_wire_retains_a_nonzero_basis_state(self):
        for width in range(1, 7):
            for missing in range(width):
                initial = {1 << missing: 2j}  # Input weight four, never silently normalized.
                wires = [q for q in range(width) if q != missing]
                result = density(reset_vectors([initial], wires), width)
                self.assertEqual(result[0][0], 0)
                self.assertEqual(result[1 << missing][1 << missing], 4)

    def test_general_complex_operators_need_no_positivity_assumption(self):
        rng = random.Random(20260913)
        for width in range(5):
            size = 1 << width
            matrix = [[complex(rng.uniform(-1, 1), rng.uniform(-1, 1))
                       for _ in range(size)] for _ in range(size)]
            mass = sum(matrix[i][i] for i in range(size))
            wires = list(reversed(range(width))) + list(range(width))
            actual = reset_matrix(matrix, wires)
            for i in range(size):
                for j in range(size):
                    expected = mass if i == j == 0 else 0
                    self.assertLess(abs(actual[i][j] - expected), 1e-12)

    def test_size_and_latency_sensitive_vm_admission(self):
        for width, latency, bandwidth in ((1, 1000, 1), (2, 2000, 1),
                                          (4, 1000, 4), (6, 2000, 3)):
            with self.subTest(width=width, latency=latency, bandwidth=bandwidth):
                text = fixture(width, latency, bandwidth)
                result, ops = self.run_text(text)
                self.assertEqual((result['final_time_ns'], result['peak_qubits']),
                                 (latency, width))
                self.assertEqual(width * 1000, bandwidth * latency)
                self.assertEqual([q for _, q in ops[0].qubits], list(range(width)))
                with self.assertRaises(VMError):
                    self.run_text(text.replace(f'reset_ns: {latency} ns',
                                               f'reset_ns: {latency + 1} ns'))
                if bandwidth > 1:
                    with self.assertRaises(VMError) as caught:
                        self.run_text(text.replace(f'ancilla_bandwidth: {bandwidth} qubits/us',
                                                   f'ancilla_bandwidth: {bandwidth - 1} qubits/us'))
                    self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')

    def test_repeated_quantum_reset_does_not_license_duplicate_allocation(self):
        text = fixture(2, 1000, 20)
        request = '  @0 ns request_ancilla count=2 ancilla[0:1]\n'
        with self.assertRaises(VMError):
            self.run_text(text.replace(request, request + request))


if __name__ == '__main__':
    unittest.main()
