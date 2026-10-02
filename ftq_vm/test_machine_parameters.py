"""Single-parameter controls and hand-calculated, variable-payload bandwidth cases."""
import json
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / 'FormalRV/Examples/MachineParameters'
ROWS = json.loads((EXAMPLES / 'expected.json').read_text(encoding='utf-8'))
AXES = dict(classical='classical_data_bandwidth', routing='qubit_routing_bandwidth',
            ancilla='ancilla_bandwidth')
PARAMETERS = {
    'qubits', 'factories', 'max_parallel_gates', 'decoders', 'classical_data_bandwidth',
    'qubit_routing_bandwidth', 'ancilla_bandwidth', 'gate1q_ns', 'gate2q_ns', 'measure_ns',
    'reset_ns', 'route_latency_ns', 'decoder_latency_ns', 'magic_state_latency_ns',
    'pauli_frame_update_ns',
}


class MachineParameterTests(unittest.TestCase):
    def run_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'case.sysprog'
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path))

    def test_all_parameters_covered_and_only_target_changed(self):
        self.assertEqual({row['parameter'] for row in ROWS}, PARAMETERS)
        for row in ROWS:
            with self.subTest(name=row['name']):
                positive = parse_source(EXAMPLES / (row['name'] + '.sysprog'))
                negative = parse_source(EXAMPLES / 'controls' / (row['name'] + '.sysprog'))
                changes = {key for key in positive.machine
                           if positive.machine[key] != negative.machine[key]}
                self.assertEqual(changes, {row['parameter']})
                self.assertEqual(positive.body, negative.body)
                self.assertEqual(positive.machine[row['parameter']], row['value'])
                self.assertEqual(negative.machine[row['parameter']], row['negative_value'])

    def test_hand_calculated_physical_time_and_peak(self):
        for row in ROWS:
            with self.subTest(name=row['name']):
                result = execute(parse_source(EXAMPLES / (row['name'] + '.sysprog')))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']),
                                 (row['peak_qubits'], row['final_time_ns']))

    def test_single_parameter_violation_is_rejected(self):
        for row in ROWS:
            with self.subTest(name=row['name']):
                with self.assertRaises(VMError) as caught:
                    execute(parse_source(EXAMPLES / 'controls' / (row['name'] + '.sysprog')))
                self.assertEqual(caught.exception.info['code'], row['negative_code'])
                if row['negative_code'] == 'SERVICE_CAPACITY':
                    self.assertEqual(caught.exception.info['resource'], row['parameter'])
                    self.assertTrue(caught.exception.info['contributors'])

    def test_variable_payload_bandwidth_peaks(self):
        for row in ROWS:
            if row['volume_axis']:
                with self.subTest(name=row['name']):
                    result = execute(parse_source(EXAMPLES / (row['name'] + '.sysprog')))
                    self.assertEqual(result['service_peaks'][AXES[row['volume_axis']]], row['rate'])

    def test_adjacent_windows_fit_but_one_ns_overlap_does_not(self):
        for axis, time, operation in [('classical', 7500, 'syndrome[3:5]'),
                                       ('routing', 1500, 'route'),
                                       ('ancilla', 1500, 'request_ancilla')]:
            with self.subTest(axis=axis):
                text = read_program(EXAMPLES / (axis + '_adjacent.sysprog')).replace('\r\n', '\n')
                old = f'@{time} ns  {operation}'
                self.assertEqual(text.count(old), 1)
                changed = text.replace(old, f'@{time-1} ns  {operation}', 1)
                # Preserve chronological source order after moving ancilla preparation.
                head, body = changed.split('program[', 1)
                declaration, *lines = body.splitlines()
                lines.sort(key=lambda line: int(line.strip().split()[0][1:]))
                changed = head + 'program[' + declaration + '\n' + '\n'.join(lines) + '\n'
                with self.assertRaises(VMError) as caught:
                    self.run_text(changed)
                self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')
                self.assertEqual(caught.exception.info['resource'], AXES[axis])

    def test_larger_payload_cannot_hide_behind_same_call_count(self):
        text = read_program(EXAMPLES / 'ancilla_fractional.sysprog').replace('\r\n', '\n')
        # One request still, but four qubits / 1.5 us needs three qubits/us, not two.
        text = text.replace('ancilla: 3', 'ancilla: 4').replace('count=3', 'count=4')
        text = text.replace('ancilla[0:2]', 'ancilla[0:3]').replace('qubits: 3 total', 'qubits: 4 total')
        with self.assertRaises(VMError) as caught:
            self.run_text(text)
        self.assertEqual(caught.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(caught.exception.info['resource'], 'ancilla_bandwidth')

    def test_batch_becomes_ready_only_after_preparation_latency(self):
        text = read_program(EXAMPLES / 'ancilla_latency.sysprog').replace('\r\n', '\n')
        self.assertIn('@1250 ns  H', text)
        with self.assertRaises(VMError) as caught:
            self.run_text(text.replace('@1250 ns  H', '@1249 ns  H', 1))
        self.assertEqual(caught.exception.info['code'], 'QUBIT_BUSY')


if __name__ == '__main__':
    unittest.main()
