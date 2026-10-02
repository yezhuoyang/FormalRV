"""Hand-calculated opaque-call plus explicit-decoder composition controls."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/ScalableResourceBounds/mixed_call_decoder.sysprog')


class MixedCallDecoderTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mixed.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], code)

    def test_exact_time_space_and_decoder_work(self):
        result = execute(parse_source(SOURCE))
        self.assertEqual((result['operations'], result['peak_qubits'], result['final_time_ns']),
                         (12, 2, 7800))
        self.assertEqual(result['reserved_until_ns'], 7800)
        self.assertEqual(result['lower_bound_evidence']['service_time_ns']['decoders'], 3300)
        self.assertEqual(result['lower_bound_evidence']['service_release_ns']['decoders'], 500)
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 3800)
        self.assertEqual(len(result['calls']), 3)
        self.assertEqual(result['reserved_service_peaks'], {
            'factories': 0, 'max_parallel_gates': 1, 'decoders': 1,
            'classical_data_bandwidth': 2, 'qubit_routing_bandwidth': 3,
            'ancilla_bandwidth': 0})

    def test_one_ns_early_next_call_exceeds_classical_capacity(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace('every 2600 ns:', 'every 2599 ns:'),
                    'CALL_SERVICE_CAPACITY')

    def test_decoder_latency_changes_occupied_interval(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('react=1100', 'react=1101')
        text = text.replace('decode_syndrome=1100', 'decode_syndrome=1101')
        text = text.replace('decoder_latency_ns: 1100 ns', 'decoder_latency_ns: 1101 ns')
        self.reject(text, 'PROGRAM_BUDGET')
        # Give the final decoder one extra ns; its overlap with the next whole-call
        # reservation must still be rejected independently of the program deadline.
        self.reject(text.replace('runtime: 7800 ns', 'runtime: 7801 ns'),
                    'CALL_SERVICE_CAPACITY')

    def test_zero_decoders_rejected(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'decoders: 1 total', 'decoders: 0 total', 1), 'SERVICE_CAPACITY')

    def test_zero_gate_slots_rejected(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'max_parallel_gates: 1 total', 'max_parallel_gates: 0 total', 1), 'SERVICE_CAPACITY')

    def test_routing_bandwidth_rejected(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'qubit_routing_bandwidth: 3 qubits/us', 'qubit_routing_bandwidth: 2 qubits/us', 1),
            'SERVICE_CAPACITY')

    def test_classical_bandwidth_rejected(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'classical_data_bandwidth: 2 bits/us', 'classical_data_bandwidth: 1 bits/us', 1),
            'SERVICE_CAPACITY')


if __name__ == '__main__':
    unittest.main()
