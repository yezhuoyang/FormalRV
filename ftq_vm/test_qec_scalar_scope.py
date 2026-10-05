"""Independent scalar binding, physical qubit count and latency regression checks."""
from pathlib import Path
import unittest

from ftq_vm.sysprog import VMError
from scripts.vm_audits.audit_qec_scalar_scope import audit
from scripts.vm_audits.audit_current_paper_extraction import machine_field
from scripts.vm_audits.audit_paper_local_frames import run_text
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/ScalarScope'


class QecScalarScopeTests(unittest.TestCase):
    def test_saved_compiler_profiles(self):
        self.assertEqual(len(audit()['cases']), 2)

    def test_caller_scalar_changes_live_qubits(self):
        text = read_program(ROOT / 'scope90.sysprog').replace('\r\n', '\n')
        for k in [1, 2, 3]:
            with self.subTest(k=k):
                result = run_text(text.replace('witness k=3', f'witness k={k}'))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (5*k, 90))
        with self.assertRaises(VMError) as caught:
            run_text(text.replace('witness k=3', 'witness k=4'))
        self.assertEqual(caught.exception.info['code'], 'QUBIT_CAPACITY')

    def test_unbound_call_scalar_is_not_defaulted(self):
        text = read_program(ROOT / 'scope90.sysprog').replace('\r\n', '\n')
        self.assertEqual(text.count('call touchSized(k, 0)'), 1)
        with self.assertRaises(VMError) as caught:
            run_text(text.replace('call touchSized(k, 0)', 'call touchSized(missing, 0)'))
        self.assertEqual(caught.exception.info['code'], 'UNBOUND_PARAMETER')

    def test_machine_latency_is_enforced(self):
        for latency in [90, 170]:
            text = read_program(ROOT / f'scope{latency}.sysprog').replace('\r\n', '\n')
            with self.assertRaises(VMError):
                run_text(machine_field(text, 'pauli_frame_update_ns', latency+1))


if __name__ == '__main__':
    unittest.main()
