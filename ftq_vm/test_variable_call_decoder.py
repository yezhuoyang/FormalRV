"""Variable call spans, empty calls and nested decoder suffixes under explicit capacities."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/ScalableResourceBounds/variable_call_decoder.sysprog')


class VariableCallDecoderTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'variable.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], code)

    def test_exact_resources_and_empty_call(self):
        result = execute(parse_source(SOURCE))
        self.assertEqual((result['operations'], result['peak_qubits'], result['final_time_ns']),
                         (12, 2, 9000))
        self.assertEqual(result['reserved_peak_qubits'], 2)
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 3600)
        self.assertEqual([call['execution_time_ns'] for call in result['calls']], [0, 800, 1600])
        self.assertEqual([call['private_reservation_qubits'] for call in result['calls']], [0, 1, 1])
        self.assertTrue(all(call['returned_ancilla_qubits'] == 0 for call in result['calls']))

    def test_ancilla_bandwidth(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'ancilla_bandwidth: 4 qubits/us', 'ancilla_bandwidth: 3 qubits/us', 1), 'SERVICE_CAPACITY')

    def test_classical_bandwidth(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'classical_data_bandwidth: 2 bits/us', 'classical_data_bandwidth: 1 bits/us', 1),
            'SERVICE_CAPACITY')

    def test_decoder_count(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'decoders: 1 total', 'decoders: 0 total', 1), 'SERVICE_CAPACITY')

    def test_decoder_latency_exposes_suffix_overlap(self):
        text = (read_program(SOURCE).replace('\r\n', '\n')
                .replace('react=700', 'react=701')
                .replace('decode_syndrome=700', 'decode_syndrome=701')
                .replace('decoder_latency_ns: 700 ns', 'decoder_latency_ns: 701 ns')
                .replace('runtime: 9000 ns', 'runtime: 20000 ns'))
        self.reject(text, 'SERVICE_CAPACITY')

    def test_whole_call_reservation_before_its_measurements(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'every 3000 ns:', 'every 1499 ns:'), 'CALL_SERVICE_CAPACITY')

    def test_retained_data_counts_against_private_workspace(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'qubits: 2 total', 'qubits: 1 total', 1), 'QUBIT_CAPACITY')

    def test_retired_ancilla_names_stay_fresh(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'ancilla[base + j]', 'ancilla[j]'), 'SSA_REALLOCATION')

    def test_singleton_route_is_rejected(self):
        source = read_program(SOURCE.with_name('mixed_call_decoder.sysprog')).replace('\r\n', '\n')
        self.assertIn('route  data[0], data[1]', source)
        self.reject(source.replace('route  data[0], data[1]', 'route  data[0]', 1), 'ARITY')


if __name__ == '__main__':
    unittest.main()
