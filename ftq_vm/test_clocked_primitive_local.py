"""Audit delayed opaque calls against the independently checked Lean fixture."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/ScalableResourceBounds/clocked_primitive_local.sysprog')


class ClockedPrimitiveLocalTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'delayed-call.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], code)

    def test_exact_physical_and_reserved_finish(self):
        result = execute(parse_source(SOURCE))
        self.assertEqual((result['operations'], result['peak_qubits'], result['final_time_ns']),
                         (5, 3, 1896))
        self.assertEqual(result['reserved_until_ns'], 1921)
        self.assertEqual(result['reserved_peak_qubits'], 3)
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 1301)
        self.assertEqual(result['calls'][0]['returned_ancilla_qubits'], 0)

    def test_later_call_preserves_peak_and_lower_bound(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('@321 ns', '@1000 ns')
        result = self.run_text(text.replace('runtime: 1921 ns', 'runtime: 2600 ns'))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (3, 2575))
        self.assertEqual(result['reserved_until_ns'], 2600)
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 1301)

    def test_budget_must_cover_opaque_return(self):
        # 1900 covers the physical finish at 1896, but not the call return at 1921.
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace('runtime: 1921 ns',
                                                              'runtime: 1900 ns'),
                    'PROGRAM_BUDGET')

    def test_ancilla_bandwidth_still_applies_after_delay(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'ancilla_bandwidth: 2 qubits/us', 'ancilla_bandwidth: 1 qubits/us', 1),
            'SERVICE_CAPACITY')

    def test_machine_qubit_capacity_still_applies_after_delay(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'qubits: 3 total', 'qubits: 2 total', 1), 'QUBIT_CAPACITY')


if __name__ == '__main__':
    unittest.main()
