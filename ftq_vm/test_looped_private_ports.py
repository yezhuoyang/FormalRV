"""Fresh identities, bounded live storage and variable machine constraints inside a gadget loop."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

SOURCE = (Path(__file__).resolve().parents[1] /
          'FormalRV/Examples/ScalableResourceBounds/looped_private_ports.sysprog')


class LoopedPrivatePortsTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'loops.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def reject(self, text, codes):
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertIn(caught.exception.info['code'], codes)

    def test_exact_live_storage_and_full_call_reservation(self):
        result = self.run_text(read_program(SOURCE).replace('\r\n', '\n'))
        self.assertEqual((result['operations'], result['peak_qubits'], result['final_time_ns']),
                         (12, 4, 3260))
        self.assertEqual((result['reserved_peak_qubits'], result['reserved_until_ns']), (4, 3300))
        self.assertEqual(result['calls'][0]['private_reservation_qubits'], 1)
        self.assertEqual(result['calls'][0]['returned_ancilla_qubits'], 0)
        self.assertEqual(result['service_peaks']['ancilla_bandwidth'], 2)

    def test_retired_identity_cannot_be_reallocated(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace('ancilla[base + i]', 'ancilla[base]'),
                    ('SSA_REALLOCATION',))

    def test_all_three_releases_are_required(self):
        text = read_program(SOURCE).replace('\r\n', '\n')
        self.reject('\n'.join(line for line in text.splitlines() if 'release_ancilla' not in line),
                    ('ANCILLA_LEAK', 'GADGET_RETURN', 'QUBIT_CAPACITY'))

    def test_low_ancilla_bandwidth_is_rejected(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace(
            'ancilla_bandwidth: 2 qubits/us', 'ancilla_bandwidth: 1 qubits/us', 1),
            ('SERVICE_CAPACITY', 'CALL_SERVICE_CAPACITY'))

    def test_preparation_latency_controls_first_use(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace('reset_ns: 700 ns',
            'reset_ns: 701 ns').replace('request_ancilla=700', 'request_ancilla=701'),
            ('QUBIT_BUSY',))

    def test_gate_latency_controls_parallel_capacity(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace('gate1q_ns: 180 ns',
            'gate1q_ns: 181 ns').replace('gate1q=180', 'gate1q=181'),
            ('SERVICE_CAPACITY', 'GADGET_SERVICE_BUDGET'))

    def test_short_call_span_is_rejected(self):
        self.reject(read_program(SOURCE).replace('\r\n', '\n').replace('spans 3300 ns:', 'spans 3259 ns:'),
                    ('CALL_SPAN', 'GADGET_SERVICE_BUDGET'))


if __name__ == '__main__':
    unittest.main()
