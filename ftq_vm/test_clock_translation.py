"""Uniform clock shifts must preserve every service rate and protocol dependency."""
from pathlib import Path
import re
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples'


def delayed_program(text, delta):
    prefix, body = text.split('program[data:', 1)
    prefix = re.sub(r'(spec program:\s*resource \{[^}]*runtime: )(\d+)( ns)',
                    lambda match: match[1] + str(int(match[2]) + delta) + match[3], prefix)
    body = re.sub(r'@(\d+) ns', lambda match: '@' + str(int(match[1]) + delta) + ' ns', body)
    return prefix + 'program[data:' + body


class ClockTranslationTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'shift.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_shifted_nested_protocol_and_all_service_axes(self):
        path = ROOT / 'MixedSystemCalls/mixed_two.sysprog'
        original = read_program(path).replace('\r\n', '\n')
        base = execute(parse_source(path))
        self.assertTrue(all(value > 0 for value in base['service_peaks'].values()))
        for delta in (1, 700, 1000000000):
            with self.subTest(delta=delta):
                result = self.run_text(delayed_program(original, delta))
                for key in ('operations', 'peak_qubits', 'reserved_peak_qubits',
                            'service_peaks', 'reserved_service_peaks'):
                    self.assertEqual(result[key], base[key], key)
                self.assertEqual(result['final_time_ns'], base['final_time_ns'] + delta)
                self.assertEqual(result['reserved_until_ns'], base['reserved_until_ns'] + delta)
                self.assertEqual([(c['start_ns'], c['end_ns']) for c in result['calls']],
                                 [(c['start_ns'] + delta, c['end_ns'] + delta)
                                  for c in base['calls']])

    def test_shifted_returned_decoder_readiness(self):
        original = read_program(ROOT / 'MixedSystemCalls/classical_return.sysprog').replace('\r\n', '\n')
        result = self.run_text(delayed_program(original, 700))
        self.assertEqual(result['final_time_ns'], 3750)
        self.assertEqual(result['peak_qubits'], 1)

    def test_checked_delayed_composite_text(self):
        base = execute(parse_source(ROOT / 'GadgetServices/composite_calls.sysprog'))
        result = execute(parse_source(ROOT / 'GadgetServices/composite_delayed.sysprog'))
        self.assertEqual(result['final_time_ns'], 4200)
        self.assertEqual(result['reserved_until_ns'], 4700)
        for key in ('operations', 'peak_qubits', 'reserved_peak_qubits',
                    'service_peaks', 'reserved_service_peaks'):
            self.assertEqual(result[key], base[key], key)

    def test_shifting_only_the_callee_does_not_make_records_ready(self):
        original = read_program(ROOT / 'MixedSystemCalls/classical_return.sysprog').replace('\r\n', '\n')
        text = original.replace('@0 ns  call readout()', '@700 ns  call readout()')
        text = text.replace('runtime: 3050 ns', 'runtime: 3750 ns')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')
        # Separate the data footprints to isolate the classical readiness obligation.
        text = text.replace('program[data: 1', 'program[data: 2')
        text = text.replace('qubits: 1 total', 'qubits: 2 total')
        text = text.replace('pauli_frame_update  X data[0]', 'pauli_frame_update  X data[1]')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'DECODE_REQUIRED')


if __name__ == '__main__':
    unittest.main()
