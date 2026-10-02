"""A full opaque call with reordered ports, preparation, release and decoder traffic."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/ScalableResourceBounds/permuted_ports.sysprog')


class PermutedPortsTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'ports.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, codes):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertIn(caught.exception.info['code'], codes)

    def test_exact_physical_and_full_call_resources(self):
        result = self.run_text(read_program(SOURCE).replace('\r\n', '\n'))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (3, 2587))
        self.assertEqual((result['reserved_peak_qubits'], result['reserved_until_ns']), (3, 2587))
        self.assertEqual(result['calls'][0]['returned_ancilla_qubits'], 0)
        self.assertEqual(result['calls'][0]['private_reservation_qubits'], 1)
        self.assertEqual(result['service_peaks'], {
            'factories': 0, 'max_parallel_gates': 2, 'decoders': 1,
            'classical_data_bandwidth': 2, 'qubit_routing_bandwidth': 0,
            'ancilla_bandwidth': 1})

    def test_register_order_call_has_the_same_resources(self):
        result = self.run_text(read_program(SOURCE).replace('\r\n', '\n').replace(
            'call prepareSense(1, 0, 0, 0)', 'call prepareSense(0, 1, 0, 0)'))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (3, 2587))

    def test_missing_decoder_fails(self):
        self.reject('\n'.join(line for line in read_program(SOURCE).replace('\r\n', '\n').splitlines()
                              if '@887 ns' not in line) + '\n', ('PENDING_SYNDROME',))

    def test_missing_release_fails(self):
        self.reject('\n'.join(line for line in read_program(SOURCE).replace('\r\n', '\n').splitlines()
                              if '@1387 ns' not in line) + '\n', ('ANCILLA_LEAK', 'GADGET_RETURN'))

    def test_preparation_latency_is_not_lost_by_transport(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace('reset_ns: 1250 ns',
                    'reset_ns: 1251 ns').replace('request_ancilla=1250',
                    'request_ancilla=1251'), ('QUBIT_BUSY',))

    def test_measurement_latency_is_not_lost_by_transport(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace('measure_ns: 750 ns',
                    'measure_ns: 751 ns').replace('measure=750',
                    'measure=751'), ('CLASSICAL_BUSY', 'RECORD_NOT_READY'))

    def test_insufficient_classical_bandwidth_fails(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'classical_data_bandwidth: 2 bits/us', 'classical_data_bandwidth: 1 bits/us', 1),
            ('SERVICE_CAPACITY', 'CALL_SERVICE_CAPACITY'))

    def test_insufficient_gate_slots_fails(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'max_parallel_gates: 2 total', 'max_parallel_gates: 1 total'),
            ('SERVICE_CAPACITY', 'CALL_SERVICE_CAPACITY'))


if __name__ == '__main__':
    unittest.main()
