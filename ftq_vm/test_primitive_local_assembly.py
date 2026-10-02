"""Independent controls for the primitive local-contract assembly example."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/ScalableResourceBounds/primitive_local.sysprog')


class PrimitiveLocalAssemblyTests(unittest.TestCase):
    def test_hand_calculated_execution_and_call_boundary(self):
        result = execute(parse_source(SOURCE))
        self.assertEqual(tuple(result[k] for k in (
            'peak_qubits', 'reserved_peak_qubits', 'final_time_ns', 'reserved_until_ns')),
            (3, 3, 1575, 1600))

    def test_relocated_private_identities_preserve_resources(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace(
            'program[data: 1, ancilla: 2,', 'program[data: 1, ancilla: 42,').replace(
            'call preparePulse(0, 0)', 'call preparePulse(0, 40)')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'relocated.sysprog'
            path.write_text(text, encoding='utf-8')
            result = execute(parse_source(path))
        self.assertEqual(tuple(result[k] for k in (
            'peak_qubits', 'reserved_peak_qubits', 'final_time_ns', 'reserved_until_ns')),
            (3, 3, 1575, 1600))

    def reject(self, replacements, code):
        text = read_program(SOURCE).replace('\r\n', '\n')
        for before, after in replacements:
            self.assertIn(before, text)
            text = text.replace(before, after)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'control.sysprog'
            path.write_text(text, encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertEqual(caught.exception.info['code'], code, caught.exception.info)
        return caught.exception.info

    def test_two_ancillas_exceed_one_qubit_per_us(self):
        error = self.reject([
            ('ancilla_bandwidth: 2 qubits/us', 'ancilla_bandwidth: 1 qubits/us')],
            'SERVICE_CAPACITY')
        self.assertEqual(error['resource'], 'ancilla_bandwidth')
        self.assertEqual((error['required'], error['capacity']), (2, 1))

    def test_one_ns_longer_preparation_invalidates_first_use(self):
        error = self.reject([
            ('reset_ns: 1301 ns', 'reset_ns: 1302 ns')], 'QUBIT_BUSY')
        self.assertEqual(error['time_ns'], 1301)

    def test_release_waits_for_last_gate(self):
        error = self.reject([
            ('@1575 ns  release_ancilla', '@1574 ns  release_ancilla')], 'QUBIT_BUSY')
        self.assertEqual(error['time_ns'], 1574)

    def test_missing_release_is_a_leak(self):
        self.reject([
            ('  @1575 ns  release_ancilla  count=2  ancilla[base:base + 1]\n', '')],
            'ANCILLA_LEAK')

    def test_local_budget_includes_borrowed_data_and_private_ancillas(self):
        self.reject([
            ('spec preparePulse:\n  resource { qubits: 3 total',
             'spec preparePulse:\n  resource { qubits: 2 total')], 'GADGET_BUDGET')


if __name__ == '__main__':
    unittest.main()
