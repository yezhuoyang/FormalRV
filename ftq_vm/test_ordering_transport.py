"""Audit release/return/caller tie ordering after source-level relocation."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from ftq_vm.test_clock_translation import delayed_program
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/MixedSystemCalls'


class OrderingTransportTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'ordering.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_release_return_and_caller_share_timestamp(self):
        base = execute(parse_source(ROOT / 'boundary_release.sysprog'))
        target = execute(parse_source(ROOT / 'boundary_relocated.sysprog'))
        for key in ('operations', 'peak_qubits', 'reserved_peak_qubits', 'final_time_ns',
                    'reserved_until_ns', 'service_peaks', 'reserved_service_peaks'):
            self.assertEqual(base[key], target[key], key)
        self.assertEqual(target['peak_qubits'], 2)
        self.assertEqual(target['final_time_ns'], 1100)

    def test_delayed_relocated_nested_returns(self):
        text = read_program(ROOT / 'boundary_relocated.sysprog').replace('\r\n', '\n')
        for delay in (1, 700, 1000000):
            with self.subTest(delay=delay):
                result = self.run_text(delayed_program(text, delay))
                self.assertEqual(result['peak_qubits'], 2)
                self.assertEqual(result['final_time_ns'], delay + 1100)

    def test_caller_cannot_use_internal_idle_gap(self):
        text = read_program(ROOT / 'boundary_relocated.sysprog').replace('\r\n', '\n')
        text = text.replace('@1000 ns  H  data[0]', '@999 ns  H  data[0]')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_release_after_return_is_rejected(self):
        text = read_program(ROOT / 'boundary_relocated.sysprog').replace('\r\n', '\n')
        text = text.replace('@1000 ns  release_ancilla', '@1001 ns  release_ancilla')
        with self.assertRaises(VMError):
            self.run_text(text)


if __name__ == '__main__':
    unittest.main()
