"""Check source offset transport with nested calls, nonzero loop origins and live reservations."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from ftq_vm.test_clock_translation import delayed_program
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/GadgetServices'


class ScopedOffsetTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'scoped.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_nonzero_lower_bound_and_nested_call_scopes(self):
        result = execute(parse_source(ROOT / 'scoped_offset.sysprog'))
        self.assertEqual(result['operations'], 18)
        self.assertEqual(result['final_time_ns'], 3500)
        self.assertEqual(result['reserved_until_ns'], 4000)
        self.assertEqual(result['peak_qubits'], 4)
        self.assertEqual(result['reserved_peak_qubits'], 4)
        self.assertEqual(len(result['calls']), 10)

    def test_uniform_offset_keeps_all_resources_and_call_intervals(self):
        path = ROOT / 'scoped_offset.sysprog'
        text = read_program(path).replace('\r\n', '\n')
        base = execute(parse_source(path))
        for delta in (0, 1, 700, 1000000000):
            with self.subTest(delta=delta):
                target = self.run_text(delayed_program(text, delta))
                for key in ('operations', 'peak_qubits', 'reserved_peak_qubits',
                            'service_peaks', 'reserved_service_peaks'):
                    self.assertEqual(target[key], base[key], key)
                self.assertEqual(target['final_time_ns'], 3500 + delta)
                self.assertEqual(target['reserved_until_ns'], 4000 + delta)
                self.assertEqual([(c['start_ns'], c['end_ns']) for c in target['calls']],
                                 [(c['start_ns'] + delta, c['end_ns'] + delta)
                                  for c in base['calls']])

    def test_shift_does_not_reduce_ancilla_bandwidth(self):
        text = read_program(ROOT / 'scoped_offset.sysprog').replace('\r\n', '\n')
        text = delayed_program(text, 1000000000)
        text = text.replace('ancilla_bandwidth: 2 qubits/us', 'ancilla_bandwidth: 1 qubits/us')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')

    def test_shift_does_not_shorten_reserved_lifetime(self):
        text = read_program(ROOT / 'scoped_offset.sysprog').replace('\r\n', '\n')
        text = delayed_program(text, 700)
        text = text.replace('qubits: 4 total', 'qubits: 3 total')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'QUBIT_CAPACITY')

    def test_empty_nested_calls_shift_returns_but_not_physical_completion(self):
        path = ROOT.parent / 'CallCompletion/nested_empty.sysprog'
        text = read_program(path).replace('\r\n', '\n')
        for delta in (0, 700, 1000000000):
            with self.subTest(delta=delta):
                result = self.run_text(delayed_program(text, delta))
                self.assertEqual(result['operations'], 0)
                self.assertEqual(result['final_time_ns'], 0)
                self.assertEqual(result['reserved_until_ns'], 3000 + delta)
                self.assertEqual(result['reserved_peak_qubits'], 0)


if __name__ == '__main__':
    unittest.main()
