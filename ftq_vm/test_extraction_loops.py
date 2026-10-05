"""Nested source-loop outputs audited independently of Lean and the OCaml compiler."""
from pathlib import Path
import unittest

from ftq_vm.sysprog import VMError
from scripts.vm_audits.audit_paper_local_frames import run_text
from scripts.vm_audits.audit_current_paper_extraction import machine_field
from scripts.program_sources import read_program, read_program_bytes


EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/ExtractionSequence'


class ExtractionLoopTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.serial = read_program(EXAMPLES / 'nested.sysprog').replace('\r\n', '\n')
        cls.wide = read_program(EXAMPLES / 'nested-wide.sysprog').replace('\r\n', '\n')

    def test_actual_nested_outputs(self):
        self.assertEqual(read_program_bytes(EXAMPLES / 'nested.qec'),
                         read_program_bytes(EXAMPLES / 'nested-wide.qec'))
        for text, duration, period in [(self.serial, 90880, 9720),
                                       (self.wide, 71520, 12880)]:
            with self.subTest(period=period):
                result = run_text(text)
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (6, duration))
                self.assertEqual(result['operations'], 148)
                self.assertEqual([call['start_ns'] for call in result['calls']],
                                 [i * period for i in range(4)])

    def test_overlapping_decoders_require_two_slots(self):
        with self.assertRaises(VMError) as raised:
            run_text(machine_field(self.wide, 'decoders', 1))
        self.assertEqual(raised.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(raised.exception.info['resource'], 'decoders')

    def test_nested_css_code_has_its_own_counts(self):
        text = read_program(EXAMPLES / 'nested-steane.sysprog').replace('\r\n', '\n')
        result = run_text(text)
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (8, 96560))
        self.assertEqual([call['start_ns'] for call in result['calls']],
                         [0, 19140, 38280, 57420])
        self.assertEqual([call['execution_time_ns'] for call in result['calls']], [19140]*4)
        with self.assertRaises(VMError) as raised:
            run_text(machine_field(text, 'qubits', 7))
        self.assertEqual(raised.exception.info['code'], 'QUBIT_CAPACITY')

    def test_shared_classical_traffic_counts_both_decoders(self):
        with self.assertRaises(VMError) as raised:
            run_text(machine_field(self.wide, 'classical_data_bandwidth', 3))
        self.assertEqual(raised.exception.info['code'], 'SERVICE_CAPACITY')
        self.assertEqual(raised.exception.info['resource'], 'classical_data_bandwidth')

    def test_new_routing_and_preparation_rates_are_enforced(self):
        for field, limit in [('qubit_routing_bandwidth', 3), ('ancilla_bandwidth', 1)]:
            with self.subTest(field=field):
                with self.assertRaises(VMError) as raised:
                    run_text(machine_field(self.wide, field, limit))
                self.assertEqual(raised.exception.info['code'], 'SERVICE_CAPACITY')
                self.assertEqual(raised.exception.info['resource'], field)

    def test_missing_iteration_cannot_satisfy_its_decoder(self):
        line = '  @38640 ns  call surfaceRound(0, 12, 12)\n'
        self.assertEqual(self.wide.count(line), 1)
        with self.assertRaises(VMError) as raised:
            run_text(self.wide.replace(line, ''))
        self.assertEqual(raised.exception.info['code'], 'RECORD_NOT_READY')

    def test_reused_loop_frame_violates_ssa(self):
        old = '@12880 ns  call surfaceRound(0, 4, 4)'
        self.assertEqual(self.wide.count(old), 1)
        with self.assertRaises(VMError) as raised:
            run_text(self.wide.replace(old, old.replace('(0, 4, 4)', '(0, 0, 4)')))
        self.assertEqual(raised.exception.info['code'], 'SSA_REALLOCATION')


if __name__ == '__main__':
    unittest.main()
