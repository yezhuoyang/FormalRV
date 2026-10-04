"""A caller budget edit must preserve, and cannot override, local gadget obligations."""
import re
import unittest

from ftq_vm.sysprog import VMError
from ftq_vm import test_source_clock_transport as clock_audit
from scripts.program_sources import read_program


def caller_runtime(source, runtime):
    changed, count = re.subn(
        r'(spec program:\s+resource \{[^}\n]*\bruntime: )\d+( ns)',
        lambda match: f'{match[1]}{runtime}{match[2]}', source)
    assert count == 1
    return changed


class SourceFieldTransportTests(unittest.TestCase):
    execute = clock_audit.SourceClockTransportTests.execute

    def setUp(self):
        path = clock_audit.EXAMPLES / 'CallStorage/nested_return.sysprog'
        self.source = read_program(path).replace('\r\n', '\n')

    def test_arbitrary_caller_allowance_preserves_implementation(self):
        original = self.execute(self.source)
        for slack in (0, 1, 137, 10**12):
            with self.subTest(slack=slack):
                moved = self.execute(caller_runtime(self.source, 1100 + slack))
                for key in ('final_time_ns', 'peak_qubits', 'operations', 'reserved_until_ns',
                            'reserved_peak_qubits', 'service_peaks', 'reserved_service_peaks',
                            'calls'):
                    self.assertEqual(moved[key], original[key], key)
                self.assertEqual(moved['final_time_ns'], 1100)
                self.assertEqual(moved['peak_qubits'], 1)

    def test_shorter_caller_runtime_still_fails(self):
        with self.assertRaises(VMError) as caught:
            self.execute(caller_runtime(self.source, 1099))
        self.assertEqual(caught.exception.info['code'], 'PROGRAM_BUDGET')

    def test_more_caller_time_cannot_hide_insufficient_ancilla_bandwidth(self):
        changed = caller_runtime(self.source, 10**12).replace(
            'ancilla_bandwidth: 1 qubits/us', 'ancilla_bandwidth: 0 qubits/us', 1)
        self.assertNotEqual(changed, self.source)
        with self.assertRaises(VMError) as caught:
            self.execute(changed)
        self.assertEqual(caught.exception.info['code'], 'GADGET_SERVICE_BUDGET')
        self.assertEqual(caught.exception.info['resource'], 'ancilla_bandwidth')

    def test_more_caller_time_cannot_hide_wrong_private_return_count(self):
        changed = caller_runtime(self.source, 10**12).replace(
            'returned_ancilla_qubits: 1 total', 'returned_ancilla_qubits: 0 total', 1)
        with self.assertRaises(VMError) as caught:
            self.execute(changed)
        self.assertEqual(caught.exception.info['code'], 'GADGET_RETURN')

    def test_more_caller_time_cannot_hide_insufficient_qubit_budget(self):
        changed = caller_runtime(self.source, 10**12).replace(
            'spec program:\n  resource { qubits: 1 total',
            'spec program:\n  resource { qubits: 0 total')
        with self.assertRaises(VMError) as caught:
            self.execute(changed)
        self.assertEqual(caught.exception.info['code'], 'PROGRAM_BUDGET')


if __name__ == '__main__':
    unittest.main()
