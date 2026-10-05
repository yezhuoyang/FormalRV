"""Concrete frame-call resources, independently of the QEC family/quantum checker."""
from pathlib import Path
import unittest

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.vm_audits.audit_paper_local_frames import run_text
from scripts.vm_audits.audit_current_paper_extraction import machine_field
from scripts.program_sources import read_program, read_program_bytes


EXAMPLES = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/FamilyCalls'


class FamilyCallTests(unittest.TestCase):
    def test_actual_frame_call_machine_latencies(self):
        self.assertEqual(read_program_bytes(EXAMPLES / 'frame30.qec'),
                         read_program_bytes(EXAMPLES / 'frame90.qec'))
        for latency in [30, 90]:
            with self.subTest(latency=latency):
                result = execute(parse_source(EXAMPLES / f'frame{latency}.sysprog'))
                self.assertEqual((result['final_time_ns'], result['peak_qubits']), (latency, 5))
                self.assertEqual(result['operations'], 1)
                self.assertEqual(len(result['calls']), 1)

    def test_machine_change_cannot_keep_old_call_contract(self):
        text = read_program(EXAMPLES / 'frame30.sysprog').replace('\r\n', '\n')
        with self.assertRaises(VMError):
            run_text(machine_field(text, 'pauli_frame_update_ns', 90))

    def test_quantum_axis_is_a_separate_proof_obligation(self):
        # Equal resource use is insufficient for quantum correctness. The matching
        # Lean control in FamilyCalls.Controls refuses this changed observable.
        text = read_program(EXAMPLES / 'frame30.sysprog').replace('\r\n', '\n')
        self.assertEqual(text.count('Z data[0:4]'), 1)
        result = run_text(text.replace('Z data[0:4]', 'X data[0:4]'))
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (30, 5))


if __name__ == '__main__':
    unittest.main()
