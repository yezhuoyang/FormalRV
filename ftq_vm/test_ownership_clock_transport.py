"""Whole-call exclusion and machine admission after translation to a later epoch."""
import unittest

from ftq_vm.sysprog import VMError
from ftq_vm import test_source_clock_transport as clock_audit
from scripts.program_sources import read_program


class OwnershipClockTransportTests(unittest.TestCase):
    execute = clock_audit.SourceClockTransportTests.execute

    def source(self):
        return read_program(clock_audit.EXAMPLES / 'CallBoundary/ancilla_outputs.sysprog').replace('\r\n', '\n')

    def test_release_exactly_at_return_remains_valid(self):
        source = (self.source().replace('  @1000 ns  H  ancilla[0]\n', '')
                  .replace('  @1000 ns  H  ancilla[1]\n', '')
                  .replace('@1100 ns  release_ancilla', '@1000 ns  release_ancilla'))
        for delta in (0, 137, 10**9):
            with self.subTest(delta=delta):
                result = self.execute(clock_audit.shifted(source, delta))
                self.assertEqual(result['final_time_ns'], 1000 + delta)
                self.assertEqual(result['reserved_until_ns'], 1000 + delta)
                self.assertEqual(result['peak_qubits'], 4)
                self.assertEqual(result['reserved_peak_qubits'], 4)

    def test_release_one_ns_before_return_is_rejected_after_translation(self):
        source = (self.source().replace('  @1000 ns  H  ancilla[0]\n', '')
                  .replace('  @1000 ns  H  ancilla[1]\n', '')
                  .replace('@1100 ns  release_ancilla', '@999 ns  release_ancilla'))
        for delta in (0, 137, 10**9):
            with self.subTest(delta=delta), self.assertRaises(VMError) as caught:
                self.execute(clock_audit.shifted(source, delta))
            self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_internal_idle_gap_does_not_make_borrowed_data_available(self):
        source = self.source().replace('  @1000 ns  H  ancilla[0]',
                                       '  @500 ns  H  data[0]\n  @1000 ns  H  ancilla[0]')
        for delta in (0, 137, 10**9):
            with self.subTest(delta=delta), self.assertRaises(VMError) as caught:
                self.execute(clock_audit.shifted(source, delta))
            self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def test_translated_disjoint_calls_still_need_preparation_bandwidth(self):
        source = self.source().replace('ancilla_bandwidth: 10 qubits/us',
                                       'ancilla_bandwidth: 1 qubits/us', 1)
        with self.assertRaises(VMError) as caught:
            self.execute(clock_audit.shifted(source, 137))
        self.assertEqual(caught.exception.info['resource'], 'ancilla_bandwidth')

    def test_translated_disjoint_calls_still_need_gate_capacity(self):
        source = self.source().replace('max_parallel_gates: 2 total',
                                       'max_parallel_gates: 1 total', 1)
        with self.assertRaises(VMError) as caught:
            self.execute(clock_audit.shifted(source, 137))
        self.assertEqual(caught.exception.info['resource'], 'max_parallel_gates')


if __name__ == '__main__':
    unittest.main()
