"""Independent text audits of caller-frame relocation; no Lean evaluator is used."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/ScalableResourceBounds'


class RegisterOffsetTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'relocated.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, codes):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertIn(caught.exception.info['code'], codes)

    def decoder_text(self, offset):
        text = read_program(EXAMPLES / 'permuted_decoder_band.sysprog').replace('\r\n', '\n')
        return (text.replace('syndrome[12]', f'syndrome[{12 + offset}]')
                .replace('syndrome[11]', f'syndrome[{11 + offset}]')
                .replace('syndrome[11:12]', f'syndrome[{11 + offset}:{12 + offset}]')
                .replace('syndrome: 13', f'syndrome: {13 + offset}'))

    def private_text(self, offset):
        text = read_program(EXAMPLES / 'looped_private_ports.sysprog').replace('\r\n', '\n')
        return (text.replace('call prepareEach(0)', f'call prepareEach({offset})')
                .replace('program[data: 3, ancilla: 3',
                         f'program[data: 3, ancilla: {3 + offset}'))

    def test_record_offsets_preserve_time_and_all_service_peaks(self):
        reference = self.run_text(self.decoder_text(0))
        for offset in (1, 37, 100000):
            with self.subTest(offset=offset):
                result = self.run_text(self.decoder_text(offset))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (2, 2600))
                self.assertEqual(result['service_peaks'], reference['service_peaks'])

    def test_private_offsets_preserve_live_storage_and_call_reservation(self):
        for offset in (0, 3, 100000):
            with self.subTest(offset=offset):
                result = self.run_text(self.private_text(offset))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (4, 3260))
                self.assertEqual((result['reserved_peak_qubits'], result['reserved_until_ns']),
                                 (4, 3300))

    def test_unrelocated_decoder_is_rejected(self):
        self.reject(self.decoder_text(37).replace('syndrome[48:49]', 'syndrome[11:12]'),
                    ('RECORD_NOT_READY',))

    def test_relocation_does_not_increase_decoder_capacity(self):
        self.reject(self.decoder_text(37).replace('decoders: 1 total', 'decoders: 0 total'),
                    ('SERVICE_CAPACITY',))

    def test_relocation_does_not_increase_classical_bandwidth(self):
        self.reject(self.decoder_text(37).replace('classical_data_bandwidth: 4 bits/us',
                                                 'classical_data_bandwidth: 3 bits/us'),
                    ('SERVICE_CAPACITY',))

    def test_relocation_does_not_increase_ancilla_bandwidth(self):
        self.reject(self.private_text(100000).replace('ancilla_bandwidth: 2 qubits/us',
                    'ancilla_bandwidth: 1 qubits/us', 1),
                    ('SERVICE_CAPACITY', 'CALL_SERVICE_CAPACITY'))


if __name__ == '__main__':
    unittest.main()
