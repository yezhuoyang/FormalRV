"""Audit explicit caller bases and equivalent arithmetic on the real large gadget."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25Fast/repeat21.sysprog')


class Surface25SourceNormalizationTests(unittest.TestCase):
    def two_calls(self):
        return (read_program(SOURCE).replace('\r\n', '\n').replace('i < 21', 'i < 2')
                .replace('runtime_min: 3969000 ns', 'runtime_min: 378000 ns')
                .replace('runtime: 4455675 ns', 'runtime: 424350 ns'))

    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'named-bases.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def shifted(self):
        return (self.two_calls()
                .replace('program[data: 625', 'program[data: 632')
                .replace('surfaceRound(0, 624 * i, 624 * i)',
                         'surfaceRound(7, 100 + 624 * i, 200 + 624 * i)')
                .replace('syndrome[624 * i:624 * i + 623]',
                         'syndrome[200 + 624 * i:200 + 624 * i + 623]'))

    def reject(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], code)

    def test_nonzero_bases_retain_all_resources(self):
        result = self.run_text(self.shifted())
        self.assertEqual((result['operations'], result['peak_qubits'], result['final_time_ns']),
                         (10418, 1140, 424350))
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 378000)
        self.assertEqual(result['lower_bound_evidence']['qubits'], 632)
        self.assertEqual(result['service_peaks']['ancilla_bandwidth'], 16)
        self.assertEqual(result['service_peaks']['qubit_routing_bandwidth'], 16)
        self.assertEqual(result['service_peaks']['classical_data_bandwidth'], 63)
        self.assertEqual(result['service_peaks']['decoders'], 1)

    def test_nested_closed_offsets(self):
        text = re.sub(r'\babase \+ 17\b', 'abase + (8 + 9)', self.shifted())
        text = text.replace('dbase + 1:', 'dbase + (3 / 3):')
        result = self.run_text(text)
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (1140, 424350))

    def test_missing_decoder_relocation_is_rejected(self):
        text = self.shifted().replace('syndrome[200 + 624 * i:200 + 624 * i + 623]',
                                      'syndrome[624 * i:624 * i + 623]')
        self.reject(text, 'RECORD_NOT_READY')

    def test_data_register_bound_is_not_erased(self):
        self.reject(self.shifted().replace('program[data: 632', 'program[data: 631'),
                    'REGISTER_BOUNDS')

    def test_free_base_is_not_default_zero(self):
        self.reject(self.shifted().replace('surfaceRound(7, 100 +', 'surfaceRound(missing, 100 +'),
                    'UNBOUND_PARAMETER')

    def test_shifted_ancilla_bandwidth_still_matters(self):
        self.reject(self.shifted().replace('ancilla_bandwidth: 16 qubits/us',
                                          'ancilla_bandwidth: 15 qubits/us', 1),
                    'SERVICE_CAPACITY')


if __name__ == '__main__':
    unittest.main()
