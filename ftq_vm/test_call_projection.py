"""R2 family-argument erasure must retain scalar counts and fresh call frames."""
from pathlib import Path
import unittest

from ftq_vm.sysprog import VMError
from scripts.vm_audits.audit_paper_local_frames import run_text
from scripts.vm_audits.audit_current_paper_extraction import machine_field
from scripts.program_sources import read_program, read_program_bytes


EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CallProjection'


class CallProjectionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.parallel = read_program(EXAMPLES / 'parallel.sysprog').replace('\r\n', '\n')
        cls.serial = read_program(EXAMPLES / 'serial.sysprog').replace('\r\n', '\n')
        cls.nested = read_program(EXAMPLES / 'nested.sysprog').replace('\r\n', '\n')

    def test_machine_sensitive_calls(self):
        self.assertEqual(read_program_bytes(EXAMPLES / 'parallel.qec'),
                         read_program_bytes(EXAMPLES / 'serial.qec'))
        for text, finish, peak, actual, reserved in [
                (self.parallel, 500, 8, 6, 8), (self.serial, 1000, 7, 4, 4),
                (self.nested, 500, 8, 6, 8)]:
            with self.subTest(finish=finish, nested=text == self.nested):
                result = run_text(text)
                self.assertEqual((result['final_time_ns'], result['peak_qubits']), (finish, peak))
                self.assertEqual(result['operations'], 4)
                self.assertEqual(result['service_peaks']['ancilla_bandwidth'], actual)
                self.assertEqual(result['reserved_service_peaks']['ancilla_bandwidth'], reserved)

    def test_opaque_reservations_are_enforced(self):
        # The two bodies use 6 qubits/us, but each call reserves its 4 qubits/us contract.
        for text in [self.parallel, self.nested]:
            with self.assertRaises(VMError) as raised:
                run_text(machine_field(text, 'ancilla_bandwidth', 7))
            self.assertEqual(raised.exception.info['code'], 'CALL_SERVICE_CAPACITY')
            self.assertEqual(raised.exception.info['resource'], 'ancilla_bandwidth')

    def test_wrong_frame_cannot_alias_a_live_call(self):
        for text, name in [(self.parallel, 'reserve'), (self.nested, 'outer')]:
            old = f'call {name}(2, 1)'
            self.assertEqual(text.count(old), 1)
            with self.assertRaises(VMError):
                run_text(text.replace(old, f'call {name}(2, 0)'))

    def test_changed_count_is_checked_against_the_local_contract(self):
        old = 'call reserve(2, 1)'
        self.assertEqual(self.parallel.count(old), 1)
        with self.assertRaises(VMError):
            run_text(self.parallel.replace(old, 'call reserve(3, 1)'))

    def test_preparation_latency_changes_admission(self):
        with self.assertRaises(VMError):
            run_text(machine_field(self.parallel, 'reset_ns', 501))


if __name__ == '__main__':
    unittest.main()
