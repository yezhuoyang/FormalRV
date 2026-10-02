"""Independent checks of loops, nested calls, and interleaved caller system calls."""
import json
from pathlib import Path
import tempfile
import unittest

from ftq_vm.mixed_call_cases import CASES, DEST, source
from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program


class MixedCallTests(unittest.TestCase):
    def test_hand_calculations_and_nested_occurrences(self):
        for name, iterations, bandwidth, period in CASES:
            with self.subTest(name=name):
                path = DEST / (name + '.sysprog')
                self.assertEqual(read_program(path).replace('\r\n', '\n'),
                                 source(iterations, bandwidth, period))
                observed = execute(parse_source(path))
                self.assertEqual(observed['peak_qubits'], 6)
                self.assertEqual(observed['reserved_peak_qubits'], 6)
                self.assertEqual(observed['final_time_ns'], iterations * period)
                self.assertEqual(observed['reserved_until_ns'], iterations * period)
                self.assertEqual(observed['operations'], 27 * iterations)
                self.assertEqual(len(observed['calls']), 3 * iterations)
                self.assertEqual(observed['reserved_service_peaks']['classical_data_bandwidth'],
                                 bandwidth)

    def test_all_measurements_decoded_and_every_private_qubit_released(self):
        for name, iterations, _, _ in CASES:
            with self.subTest(name=name):
                ops, _ = expand(parse_source(DEST / (name + '.sysprog')))
                written = [key for op in ops if op.kind == 'measure' for key in op.writes]
                decoded = [key for op in ops if op.kind == 'decode_syndrome' for key in op.reads]
                expected = [('c', i) for i in range(iterations)] + [
                    ('syndrome', i) for i in range(2 * iterations)]
                self.assertEqual(sorted(written), sorted(expected))
                self.assertEqual(sorted(decoded), sorted(expected))
                self.assertEqual(sum(op.kind == 'request_ancilla' for op in ops), 3 * iterations)
                self.assertEqual(sum(op.kind == 'request_magic' for op in ops), iterations)
                self.assertEqual(sum(op.kind == 'release_ancilla' for op in ops), 4 * iterations)
                self.assertFalse(any(op.kind == 'idle_extract' for op in ops))

    def test_bandwidth_tradeoff_respects_opaque_gadget_boundary(self):
        fast = execute(parse_source(DEST / 'mixed_two.sysprog'))
        slow = execute(parse_source(DEST / 'bandwidth_tradeoff.sysprog'))
        self.assertEqual(fast['service_peaks']['classical_data_bandwidth'], 21)
        self.assertEqual(fast['reserved_service_peaks']['classical_data_bandwidth'], 40)
        self.assertEqual(slow['reserved_service_peaks']['classical_data_bandwidth'], 21)
        self.assertEqual(slow['final_time_ns'] - fast['final_time_ns'], 100)
        text = read_program(DEST / 'mixed_two.sysprog').replace('\r\n', '\n')
        text = text.replace('classical_data_bandwidth: 40 bits/us',
                            'classical_data_bandwidth: 21 bits/us', 1)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'underprovisioned.sysprog'
            path.write_text(text, encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
            self.assertEqual(caught.exception.info['code'], 'CALL_SERVICE_CAPACITY')

    def test_invalid_boundary_protocol_and_capacity_controls(self):
        rows = json.loads((DEST / 'controls/expected.json').read_text(encoding='utf-8'))
        for row in rows:
            with self.subTest(name=row['name']):
                with self.assertRaises(VMError) as caught:
                    execute(parse_source(DEST / 'controls' / (row['name'] + '.sysprog')))
                self.assertEqual(caught.exception.info['code'], row['code'])


if __name__ == '__main__':
    unittest.main()
