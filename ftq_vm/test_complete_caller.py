"""Record-sensitive, complete physical replay of the framed preparation gadget."""
from dataclasses import replace
from pathlib import Path
import random
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_caller_frame import index, marginal, matrix_error
from ftq_vm.test_encoder_phase import ROOT, CASES
from ftq_vm.test_physical_instrument_transport import replay, Z_MEASURE
from ftq_vm.test_encoder_role_transport import local
from ftq_vm.test_reset_coverage import density
from scripts.program_sources import read_program


def recorded_density(branches, width):
    grouped = {}
    for vector, records in branches:
        grouped.setdefault(tuple(sorted(records.items())), []).append(vector)
    return {key: density(vectors, width) for key, vectors in grouped.items()}


class CompleteCallerTests(unittest.TestCase):
    def test_complete_outcomes_preserve_caller_mass_and_unrelated_records(self):
        rng = random.Random(20260915)
        vector = {i: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for i in range(32)}
        incoming = {('c', 7): True, ('syndrome', 0): True, ('syndrome', 7): True}
        for name in [*(name for name, _ in CASES), 'split_allocations',
                     'interleaved_allocation', 'borrowed_caller']:
            source = parse_source(ROOT / (name + '.sysprog'))
            execute(source)
            ops = sorted(expand(source)[0], key=lambda op: (op.start, op.order))
            for ports, caller in (([0, 1, 2], [3, 4]), ([2, 0, 4], [1, 3])):
                placed = [replace(op, qubits=tuple((reg, ports[q]) for reg, q in op.qubits))
                          for op in ops]
                for scale in (0, 1, 2.5):
                    with self.subTest(profile=name, ports=ports, scale=scale):
                        initial = {i: a * scale for i, a in vector.items()}
                        before = marginal(density([initial], 5), caller, ports)
                        result = recorded_density(replay(placed, initial, incoming)[-1], 5)
                        self.assertEqual(len(result), 2)  # Keep the impossible outcome too.
                        for bit in (False, True):
                            records = tuple(sorted({**incoming, ('syndrome', 0): bit}.items()))
                            expected = [[0j] * 32 for _ in range(32)]
                            if not bit:
                                for a in range(4):
                                    for b in range(4):
                                        expected[index(a, 0, caller, ports)][index(b, 0, caller, ports)] = before[a][b]
                            self.assertLess(matrix_error(result[records], expected), 1e-10)

    def test_retained_measurement_transports_off_diagonal_caller_blocks(self):
        rng = random.Random(20260916)
        vector = {i: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for i in range(32)}
        before = density([vector], 5)
        off_diagonal = [[before[i][8 + j] for j in range(8)] for i in range(8)]
        self.assertGreater(abs(off_diagonal[0][1] - off_diagonal[1][0].conjugate()), 0.01)
        for bit, kraus in enumerate(Z_MEASURE):
            after = density([local(vector, 2, kraus)], 5)
            for a in range(4):
                for b in range(4):
                    for i in range(8):
                        for j in range(8):
                            expected = (before[8 * a + i][8 * b + j]
                                        if (i >> 2) == bit and (j >> 2) == bit else 0)
                            self.assertAlmostEqual(after[8 * a + i][8 * b + j], expected)

    def test_wrong_decoder_record_fails_in_both_resource_and_quantum_audits(self):
        text = read_program(ROOT / 'borrowed_caller.sysprog').replace('\r\n', '\n')
        text = text.replace('syndrome[0] -> decode_syndrome', 'syndrome[7] -> decode_syndrome')
        text = text.replace('syndrome: 1', 'syndrome: 8')  # In range, but has no producer.
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'wrong_record.sysprog'
            path.write_text(text, encoding='utf-8')
            source = parse_source(path)
            with self.assertRaises(VMError) as caught:
                execute(source)
            self.assertEqual(caught.exception.info['code'], 'RECORD_NOT_READY')
            ops = sorted(expand(source)[0], key=lambda op: (op.start, op.order))
            with self.assertRaises(AssertionError):
                replay(ops, {0: 1})


if __name__ == '__main__':
    unittest.main()
