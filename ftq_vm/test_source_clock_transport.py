"""Independent audit of whole-source clock transport, including nested private returns."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples'


def shifted(source, delta):
    prefix, body = source.split('\nprogram[', 1)
    prefix, changed = re.subn(
        r'(spec program:\s+resource \{[^}\n]*\bruntime: )(\d+)( ns)',
        lambda match: f'{match[1]}{int(match[2]) + delta}{match[3]}', prefix)
    assert changed == 1, 'The fixture must have one literal program upper bound'
    body = re.sub(r'(?m)^(\s*)@(\d+) ns',
                  lambda match: f'{match[1]}@{int(match[2]) + delta} ns', body)
    return prefix + '\nprogram[' + body


class SourceClockTransportTests(unittest.TestCase):
    def execute(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'moved.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def check_family(self, relative, peak, finish):
        source = read_program(EXAMPLES / relative).replace('\r\n', '\n')
        original = self.execute(source)
        self.assertEqual(original['reserved_peak_qubits'], peak)
        self.assertEqual(original['reserved_until_ns'], finish)
        for delta in (0, 137, 1000000000):
            with self.subTest(delta=delta):
                moved = self.execute(shifted(source, delta))
                self.assertEqual(moved['operations'], original['operations'])
                self.assertEqual(moved['peak_qubits'], original['peak_qubits'])
                self.assertEqual(moved['reserved_peak_qubits'], peak)
                self.assertEqual(moved['final_time_ns'], original['final_time_ns'] + delta)
                self.assertEqual(moved['reserved_until_ns'], finish + delta)
                self.assertEqual(moved['service_peaks'], original['service_peaks'])
                self.assertEqual(len(moved['calls']), len(original['calls']))

    def test_nested_prepare_release(self):
        self.check_family('CallStorage/nested_return.sysprog', 1, 1100)

    def test_nested_private_return_to_caller(self):
        self.check_family('LeaseTransfer/nested_transfer.sysprog', 2, 1300)

    def test_magic_output_and_factory_workspace(self):
        self.check_family('CallStorage/returned_magic.sysprog', 3, 6000)

    def test_private_return_is_not_available_one_nanosecond_early(self):
        source = read_program(EXAMPLES / 'LeaseTransfer/nested_transfer.sysprog').replace('\r\n', '\n')
        bad = shifted(source, 137).replace('@1337 ns  H  ancilla[0]',
                                          '@1336 ns  H  ancilla[0]')
        with self.assertRaises(VMError) as error:
            self.execute(bad)
        self.assertEqual(error.exception.info['code'], 'CALL_OWNERSHIP')

    def test_magic_workspace_is_counted_after_clock_transport(self):
        source = read_program(EXAMPLES / 'CallStorage/returned_magic.sysprog').replace('\r\n', '\n')
        bad = shifted(source, 137).replace('machine { qubits: 8 total', 'machine { qubits: 2 total')
        with self.assertRaises(VMError) as error:
            self.execute(bad)
        self.assertEqual(error.exception.info['code'], 'QUBIT_CAPACITY')


if __name__ == '__main__':
    unittest.main()
