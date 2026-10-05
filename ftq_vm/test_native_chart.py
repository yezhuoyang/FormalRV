"""Independent native operator audit for checked caller/port coordinate charts."""
import random
import unittest

from scripts.vm_audits.audit_encoder_maintenance import gate
from ftq_vm.test_encoder_role_transport import local
from ftq_vm.test_physical_instrument_transport import ZERO_RESET
from ftq_vm.test_reset_coverage import density
from ftq_vm.test_caller_frame import index, matrix_error


def framed(vector, width, ports, action):
    caller = [i for i in range(width) if i not in ports]
    result = {}
    for a in range(1 << len(caller)):
        local_input = {p: vector.get(index(a, p, caller, ports), 0j)
                       for p in range(1 << len(ports))}
        for p, amplitude in action(local_input).items():
            result[index(a, p, caller, ports)] = amplitude
    return result


def error(left, right):
    return max((abs(left.get(i, 0j) - right.get(i, 0j)) for i in left.keys() | right.keys()),
               default=0)


class NativeChartTests(unittest.TestCase):
    def cases(self):
        rng = random.Random(20260917)
        for width in range(2, 8):
            for size in range(2, min(width, 3) + 1):
                placements = [list(range(start, start + size))
                              for start in sorted({0, width - size})]
                placements.append(list(reversed(range(size))))
                if width > size:
                    placements.append([width - 1, *range(size - 1)])
                vector = {i: complex(rng.uniform(-1, 1), rng.uniform(-1, 1))
                          for i in range(1 << width)}
                for ports in placements:
                    yield width, ports, vector

    def test_arbitrary_complex_single_site_matrices(self):
        matrices = ([[1 + 2j, -3j], [.25, -2]], [[0, 0], [0, 0]], *ZERO_RESET)
        for width, ports, vector in self.cases():
            for q in range(len(ports)):
                for matrix in matrices:
                    with self.subTest(width=width, ports=ports, wire=q):
                        actual = local(vector, ports[q], matrix)
                        expected = framed(vector, width, ports, lambda v: local(v, q, matrix))
                        self.assertLess(error(actual, expected), 1e-12)

    def test_cnot_preserves_control_target_and_phase(self):
        for width, ports, vector in self.cases():
            for control in range(len(ports)):
                for target in range(len(ports)):
                    if control == target:
                        continue
                    with self.subTest(width=width, ports=ports, pair=(control, target)):
                        actual = gate(vector, 'CNOT', [ports[control], ports[target]])
                        expected = framed(vector, width, ports,
                                          lambda v: gate(v, 'CNOT', [control, target]))
                        self.assertLess(error(actual, expected), 1e-12)

    def test_reset_sums_unobserved_outcomes_with_caller_coherence(self):
        for width, ports, vector in self.cases():
            if width > 6:
                continue
            q = len(ports) - 1
            actual = density([local(vector, ports[q], k) for k in ZERO_RESET], width)
            expected = density([framed(vector, width, ports, lambda v: local(v, q, k))
                                for k in ZERO_RESET], width)
            self.assertLess(matrix_error(actual, expected), 1e-12)

    def test_omitting_base_or_swapping_cnot_is_detected(self):
        vector = {0: .5, 4: .5j, 9: .5, 31: -.5j}
        ports = [2, 3, 4]
        good = framed(vector, 5, ports, lambda v: gate(v, 'CNOT', [0, 1]))
        wrong_base = gate(vector, 'CNOT', [0, 1])
        wrong_direction = gate(vector, 'CNOT', [3, 2])
        self.assertGreater(error(good, wrong_base), .4)
        self.assertGreater(error(good, wrong_direction), .4)


if __name__ == '__main__':
    unittest.main()
