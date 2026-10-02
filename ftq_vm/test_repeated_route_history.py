"""Three routed gadget calls with fresh records and persistent route history."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/ScalableResourceBounds/repeated_route_history.sysprog')


class RepeatedRouteHistoryTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'history.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, code):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], code)

    def test_three_calls_exact_resources_and_lower_bound(self):
        result = self.run_text(read_program(SOURCE).replace('\r\n', '\n'))
        self.assertEqual((result['operations'], result['peak_qubits'], result['final_time_ns']),
                         (12, 2, 7800))
        self.assertEqual((result['reserved_peak_qubits'], result['reserved_until_ns']), (2, 7800))
        self.assertEqual(len(result['calls']), 3)
        self.assertEqual(result['lower_bound_evidence']['time_ns'], 3800)
        self.assertEqual(result['service_peaks']['qubit_routing_bandwidth'], 3)
        self.assertEqual(result['service_peaks']['classical_data_bandwidth'], 2)
        self.assertEqual(result['service_peaks']['decoders'], 1)

    def test_routing_bandwidth_is_size_over_duration(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('qubit_routing_bandwidth: 3 qubits/us',
                                                        'qubit_routing_bandwidth: 2 qubits/us', 1)
        self.reject(text, 'SERVICE_CAPACITY')

    def test_classical_bandwidth_still_applies(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('classical_data_bandwidth: 2 bits/us',
                                                        'classical_data_bandwidth: 1 bits/us', 1)
        self.reject(text, 'SERVICE_CAPACITY')

    def test_decoder_capacity_still_applies(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('decoders: 1 total', 'decoders: 0 total', 1)
        self.reject(text, 'SERVICE_CAPACITY')

    def test_route_cannot_be_omitted(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        text = '\n'.join(line for line in text.splitlines() if '@0 ns  route' not in line)
        self.reject(text, 'ROUTE_REQUIRED')

    def test_omitted_decodes_leave_pending_history(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        text = '\n'.join(line for line in text.splitlines() if '@1500 ns' not in line)
        self.reject(text, 'PENDING_SYNDROME')

    def test_route_latency_still_applies(self):
        text = (read_program(SOURCE).replace('\r\n', '\n').replace('route_latency_ns: 700 ns',
                                                        'route_latency_ns: 701 ns')
                .replace('transit=700', 'transit=701'))
        self.reject(text, 'QUBIT_BUSY')

    def test_call_borrowed_qubits_cannot_overlap(self):
        text = read_program(SOURCE).replace('\r\n', '\n').replace('every 2600 ns:', 'every 2599 ns:')
        self.reject(text, 'CALL_OWNERSHIP')


if __name__ == '__main__':
    unittest.main()
