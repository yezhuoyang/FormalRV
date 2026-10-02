"""Audit computed composite arguments in an enclosing caller loop."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = Path(__file__).resolve().parents[1] / (
    'FormalRV/Examples/GadgetServices/resolved_batch_scopes.sysprog')


class ResolvedBatchScopeTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_computed_arguments_and_fresh_private_frames(self):
        for n, m, epoch in [(0, 2, 700), (1, 0, 13), (3, 2, 700), (5, 4, 0)]:
            with self.subTest(n=n, m=m, epoch=epoch):
                text = read_program(SOURCE).replace('\r\n', '\n').replace(
                    'witness n=3, m=2, epoch=700', f'witness n={n}, m={m}, epoch={epoch}')
                result = self.run_text(text)
                count = n * (m + 1)
                self.assertEqual(result['operations'], count * 3)
                self.assertEqual(result['final_time_ns'], epoch + count * 1000 if count else 0)
                self.assertEqual(result['reserved_until_ns'], epoch + count * 1000 if count else 0)
                self.assertEqual(result['peak_qubits'], 2 if count else 1)
                self.assertEqual(result['reserved_peak_qubits'], 2 if count else 1)

    def test_unbound_actual_rejected(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace(
            'call batch(m + 1, 0, outer*(m + 1))', 'call batch(m + 1, 0, missing)')
        with self.assertRaises(VMError):
            self.run_text(text)

    def test_computed_nonzero_data_inputs(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace(
            'machine { qubits: 2 total', 'machine { qubits: 4 total').replace(
            'spec program:\n  resource { qubits: 2 total',
            'spec program:\n  resource { qubits: 4 total').replace(
            'program[data: 1,', 'program[data: 3,').replace(
            'call batch(m + 1, 0, outer*(m + 1))',
            'call batch(m + 1, outer, outer*(m + 1))')
        result = self.run_text(text)
        # Three persistent data qubits plus one private ancilla, released every trip.
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (4, 9700))
        self.assertEqual(result['reserved_peak_qubits'], 4)
        with self.assertRaises(VMError):
            self.run_text(text.replace('machine { qubits: 4 total', 'machine { qubits: 3 total'))

    def test_released_identity_is_not_fresh(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace(
            'call batch(m + 1, 0, outer*(m + 1))', 'call batch(m + 1, 0, 0)')
        # The physical peak would fit, but reusing retired virtual identities violates SSA.
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'SSA_REALLOCATION')

    def test_overlapping_private_frames_rejected(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace(
            'call batch(m + 1, 0, outer*(m + 1))', 'call batch(m + 1, 0, 0)').replace(
            'every (m + 1)*1000 ns:', 'every 1000 ns:')
        with self.assertRaises(VMError):
            self.run_text(text)


if __name__ == '__main__':
    unittest.main()
