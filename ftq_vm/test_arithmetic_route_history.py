"""Independent parser/executor audit of retained arithmetic and resource-sensitive admission."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/ScalableResourceBounds/arithmetic_route_history.sysprog')


class ArithmeticRouteHistoryTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'arithmetic.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], code)

    def test_actual_arithmetic_file(self):
        result = execute(parse_source(SOURCE))
        self.assertEqual((result['operations'], result['peak_qubits'], result['final_time_ns']), (12, 2, 7800))
        # All three decoder jobs follow a 500 ns measurement; their 3300 ns
        # of single-decoder work cannot start at epoch zero.
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 3800)

    def test_other_closed_arithmetic_same_values(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('data[1 + 0]', 'data[(3 * 2) / 6]')
        result = self.run_text(text)
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (2, 7800))

    def test_free_parameter_must_not_default_to_zero(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('data[0 + 0]', 'data[missing + 0]')
        self.reject(text, 'UNBOUND_PARAMETER')

    def test_wrong_record_value_is_not_equivalent(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace(
            '@1500 ns  syndrome[bit + 0]', '@1500 ns  syndrome[bit + 1]')
        text = text.replace('syndrome: bit + 1', 'syndrome: bit + 2').replace('syndrome: 3', 'syndrome: 4')
        self.reject(text, 'RECORD_NOT_READY')

    def test_bandwidth_does_not_disappear_under_normalization(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('qubit_routing_bandwidth: 3 qubits/us',
                                                        'qubit_routing_bandwidth: 2 qubits/us', 1)
        self.reject(text, 'SERVICE_CAPACITY')


if __name__ == '__main__':
    unittest.main()
