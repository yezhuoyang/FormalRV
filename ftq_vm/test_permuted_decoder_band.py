"""A shifted decoder band with reversed producers and hand-calculated tight timing."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/ScalableResourceBounds/permuted_decoder_band.sysprog')


class PermutedDecoderBandTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'band.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], code)

    def test_exact_result(self):
        result = self.run_text(read_program(SOURCE).replace('\r\n', '\n'))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (2, 2600))
        self.assertEqual(result['service_peaks']['decoders'], 1)
        self.assertEqual(result['service_peaks']['classical_data_bandwidth'], 4)

    def test_decoder_before_measurement_finish(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('@900 ns', '@899 ns')
        self.reject(text, 'RECORD_NOT_READY')

    def test_missing_input_leaves_orphan(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('syndrome[11:12]', 'syndrome[11]')
        self.reject(text, 'PENDING_SYNDROME')

    def test_no_decoder_slot(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('decoders: 1 total', 'decoders: 0 total')
        self.reject(text, 'SERVICE_CAPACITY')

    def test_classical_capacity_is_not_averaged_across_the_program(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('classical_data_bandwidth: 4 bits/us',
                                                     'classical_data_bandwidth: 3 bits/us')
        self.reject(text, 'SERVICE_CAPACITY')


if __name__ == '__main__':
    unittest.main()
