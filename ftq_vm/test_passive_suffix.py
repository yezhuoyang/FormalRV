"""Factoring memory proofs must not remove required decoders from the executed source."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/MachineParameters/decoder_slots.sysprog')


class PassiveSuffixTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'decoders.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], code)

    def test_full_source_still_accounts_for_both_decoders(self):
        result = self.run_text(read_program(SOURCE).replace('\r\n', '\n'))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (2, 3000))
        self.assertEqual(result['service_peaks']['decoders'], 2)

    def test_removing_memory_passive_suffix_is_not_a_valid_program_optimization(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        self.reject('\n'.join(line for line in text.splitlines()
                              if '-> decode_syndrome' not in line) + '\n', 'PENDING_SYNDROME')

    def test_even_one_missing_decoder_is_rejected(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        text = text.replace('  @1000 ns  syndrome[1] -> decode_syndrome  rounds=1\n', '')
        self.reject(text, 'PENDING_SYNDROME')

    def test_prefix_data_readiness_is_not_reset_with_its_clock(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        text = text.replace('  @1000 ns  syndrome[0]',
                            '  @999 ns  H  data[0]\n  @1000 ns  syndrome[0]', 1)
        self.reject(text, 'QUBIT_BUSY')


if __name__ == '__main__':
    unittest.main()
