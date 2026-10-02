"""Independent strict-VM checks for consistently renamed composite workloads."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples'


def renamed_source(text, ancilla=100, syndrome=200, classical=20):
    """Rename this two-data-qubit fixture; update virtual address bounds, not live budgets."""
    def operand(match):
        reg, address = match.groups()
        if reg == 'data':
            return f'data[1 - {address}]'
        offset = {'ancilla': ancilla, 'syndrome': syndrome, 'c': classical}[reg]
        return reg + '[' + ':'.join(f'{part} + {offset}' for part in address.split(':')) + ']'

    text = re.sub(r'\b(data|ancilla|syndrome|c)\[([^\]]+)\]', operand, text)
    for register, offset in (('ancilla', ancilla), ('syndrome', syndrome), ('c', classical)):
        text = re.sub(rf'\b{register}: (\d+)(?=[,\]])',
                      lambda m: f'{register}: {int(m[1]) + offset}', text)
    return text


class IdentityTransportTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'renamed.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def assert_same_resources(self, base, renamed):
        for key in ('operations', 'final_time_ns', 'reserved_until_ns', 'peak_qubits',
                    'reserved_peak_qubits', 'service_peaks', 'reserved_service_peaks'):
            self.assertEqual(base[key], renamed[key], key)

    def test_all_service_axes_with_nested_calls_and_loops(self):
        path = ROOT / 'MixedSystemCalls/mixed_two.sysprog'
        base = execute(parse_source(path))
        self.assertTrue(all(value > 0 for value in base['service_peaks'].values()))
        for offsets in ((100, 200, 20), (10000, 20000, 2000)):
            with self.subTest(offsets=offsets):
                renamed = self.run_text(renamed_source(read_program(path).replace('\r\n', '\n'), *offsets))
                self.assert_same_resources(base, renamed)

    def test_actual_renamed_text(self):
        source = ROOT / 'MixedSystemCalls/mixed_two.sysprog'
        target = ROOT / 'MixedSystemCalls/mixed_renamed.sysprog'
        self.assertEqual(read_program(target).replace('\r\n', '\n'),
                         renamed_source(read_program(source).replace('\r\n', '\n')))
        result = execute(parse_source(target))
        self.assertEqual(result['peak_qubits'], 6)
        self.assertEqual(result['final_time_ns'], 23800)
        self.assert_same_resources(execute(parse_source(source)), result)

    def test_noninjective_data_relocation_is_refused(self):
        text = read_program(ROOT / 'MixedSystemCalls/mixed_renamed.sysprog').replace('\r\n', '\n')
        text = re.sub(r'data\[[^\]]+\]', 'data[0]', text)
        with self.assertRaises(VMError):
            self.run_text(text)

    def test_decoder_renamed_to_unwritten_record_is_refused(self):
        text = read_program(ROOT / 'MixedSystemCalls/mixed_renamed.sysprog').replace('\r\n', '\n')
        text = text.replace('syndrome[s + 200] -> decode_syndrome',
                            'syndrome[s + 201] -> decode_syndrome')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'RECORD_NOT_READY')


if __name__ == '__main__':
    unittest.main()
