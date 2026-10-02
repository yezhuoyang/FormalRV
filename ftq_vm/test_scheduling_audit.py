"""Independent execution and deliberate corruptions of OCaml scheduler output."""
import json
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import execute, parse_source, VMError
from scripts.program_sources import read_program

EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/SystemScheduling'


class SchedulingAuditTests(unittest.TestCase):
    def test_twenty_six_hand_calculated_schedules(self):
        expected = json.loads((EXAMPLES / 'expected.json').read_text(encoding='utf-8'))
        self.assertEqual(len(expected), 26)
        for name, row in expected.items():
            with self.subTest(name=name):
                got = execute(parse_source(EXAMPLES / (name + '.sysprog')))
                self.assertEqual({key: got[key] for key in row}, row)

    def refuse(self, name, old, new, code, resource=None, extra=()):
        text = read_program(EXAMPLES / (name + '.sysprog')).replace('\r\n', '\n')
        self.assertIn(old, text)
        for before, after in extra:
            self.assertIn(before, text)
            text = text.replace(before, after, 1)
        if resource == 'factories':
            text = text.replace('factories=2', 'factories=1', 1)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'corrupt.sysprog'
            path.write_text(text.replace(old, new, 1), encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertEqual(caught.exception.info['code'], code, caught.exception.info)
        if resource:
            self.assertEqual(caught.exception.info['resource'], resource)

    def test_every_capacity_is_load_bearing(self):
        controls = [
            ('parallel_gates', 'max_parallel_gates: 2', 'max_parallel_gates: 1',
             'SERVICE_CAPACITY', 'max_parallel_gates'),
            ('parallel_preparation', 'ancilla_bandwidth: 10', 'ancilla_bandwidth: 3',
             'SERVICE_CAPACITY', 'ancilla_bandwidth'),
            ('parallel_routing', 'qubit_routing_bandwidth: 4', 'qubit_routing_bandwidth: 3',
             'SERVICE_CAPACITY', 'qubit_routing_bandwidth'),
            ('parallel_readout', 'decoders: 2', 'decoders: 1', 'SERVICE_CAPACITY', 'decoders'),
            ('parallel_readout', 'classical_data_bandwidth: 32', 'classical_data_bandwidth: 7',
             'SERVICE_CAPACITY', 'classical_data_bandwidth'),
            ('parallel_magic', 'factories: 2', 'factories: 1', 'SERVICE_CAPACITY', 'factories'),
            ('parallel_preparation', 'qubits: 8', 'qubits: 3', 'QUBIT_CAPACITY', None),
        ]
        for args in controls:
            with self.subTest(name=args[0], resource=args[-1]):
                self.refuse(*args)

    def test_callee_idle_gap_remains_exclusive(self):
        self.refuse('shared_call_exclusion', '@1000 ns  call pulse(0)',
                    '@100 ns  call pulse(0)', 'CALL_OWNERSHIP',
                    extra=[('  @900 ns  H  data[q]\n', '')])

    def test_preparation_cannot_be_used_early(self):
        self.refuse('compiled_prepare_two', '@1000 ns  H  ancilla[0]',
                    '@999 ns  H  ancilla[0]', 'QUBIT_BUSY')

    def test_earlier_upper_bound_is_rejected(self):
        self.refuse('compiled_prepare_five', 'runtime: 1300 ns', 'runtime: 1299 ns',
                    'PROGRAM_BUDGET')



class ReturnedScheduleTests(unittest.TestCase):
    def test_returned_capacity_keeps_output_live_until_release(self):
        result = execute(parse_source(EXAMPLES / 'returned_capacity.sysprog'))
        self.assertEqual([call['start_ns'] for call in result['calls']], [0, 1100])
        self.assertEqual(result['peak_qubits'], 1)
        self.assertEqual(result['final_time_ns'], 2200)

    def test_returned_outputs_are_not_implicitly_released(self):
        for name in ['returned_preparation', 'returned_magic']:
            with self.subTest(name=name):
                result = execute(parse_source(EXAMPLES / (name + '.sysprog')))
                self.assertEqual([call['start_ns'] for call in result['calls']], [0, 0])
                self.assertEqual([call['returned_ancilla_qubits'] for call in result['calls']], [1, 1])

    def test_premature_second_call_exceeds_the_qubit_machine(self):
        text = read_program(EXAMPLES / 'returned_capacity.sysprog').replace('\r\n', '\n')
        before = '@1100 ns  call prepareReturn(1)'
        self.assertIn(before, text)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'premature.sysprog'
            path.write_text(text.replace(before, '@1000 ns  call prepareReturn(1)'), encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
            self.assertEqual(caught.exception.info['code'], 'QUBIT_CAPACITY')
            self.assertEqual(caught.exception.info['required'], 2)
            self.assertEqual(caught.exception.info['capacity'], 1)

if __name__ == '__main__':
    unittest.main()
