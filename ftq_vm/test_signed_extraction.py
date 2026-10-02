"""Independent resource audit of actual mixed/signed-code OCaml outputs."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/SignedExtraction'


class SignedExtractionTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_hand_calculated_machine_variants(self):
        for name, time, peak in [('five', 12340, 6), ('five_negative', 23360, 6),
                                 ('yy', 3950, 3), ('yy_negative', 10720, 3)]:
            with self.subTest(name=name):
                result = execute(parse_source(ROOT / f'{name}.sysprog'))
                self.assertEqual((result['final_time_ns'], result['peak_qubits']), (time, peak))

    def test_each_active_machine_limit(self):
        text = read_program(ROOT / 'five.sysprog').replace('\r\n', '\n')
        changes = [('qubits: 12 total', 'qubits: 5 total'),
                   ('max_parallel_gates: 2 total', 'max_parallel_gates: 0 total'),
                   ('decoders: 2 total', 'decoders: 0 total'),
                   ('classical_data_bandwidth: 20 bits/us', 'classical_data_bandwidth: 1 bits/us'),
                   ('qubit_routing_bandwidth: 12 qubits/us', 'qubit_routing_bandwidth: 8 qubits/us'),
                   ('ancilla_bandwidth: 2 qubits/us', 'ancilla_bandwidth: 1 qubits/us'),
                   ('gate1q_ns: 90 ns', 'gate1q_ns: 91 ns'),
                   ('gate2q_ns: 130 ns', 'gate2q_ns: 131 ns'),
                   ('measure_ns: 700 ns', 'measure_ns: 701 ns'),
                   ('reset_ns: 800 ns', 'reset_ns: 801 ns'),
                   ('route_latency_ns: 600 ns', 'route_latency_ns: 601 ns'),
                   ('decoder_latency_ns: 1500 ns', 'decoder_latency_ns: 1501 ns')]
        for old, new in changes:
            with self.subTest(parameter=old), self.assertRaises(VMError):
                self.run_text(text.replace(old, new, 1))

    def test_sign_is_a_quantum_obligation(self):
        text = read_program(ROOT / 'five_negative.sysprog').replace('\r\n', '\n')
        # Removing the sign gate is resource feasible, but changes the observable.
        # The companion Lean control must reject it at the source/circuit boundary.
        lines = [line for line in text.splitlines() if '  Z  ' not in line]
        self.assertLess(len(lines), len(text.splitlines()))
        result = self.run_text('\n'.join(lines))
        self.assertEqual(result['peak_qubits'], 6)

    def test_missing_machine_names_only_missing_declaration(self):
        text = read_program(ROOT / 'five.sysprog').replace('\r\n', '\n')
        text = '\n'.join(line for line in text.splitlines() if not line.startswith('machine {'))
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'MISSING_SPEC')
        self.assertEqual(caught.exception.info['message'], 'missing required declarations: machine')


if __name__ == '__main__':
    unittest.main()
