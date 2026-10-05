"""The emitted operands and machine latency of size-checked QEC calls are observable."""
from pathlib import Path
import unittest

from ftq_vm.sysprog import VMError
from scripts.vm_audits.audit_family_extent import audit
from scripts.vm_audits.audit_current_paper_extraction import machine_field
from scripts.vm_audits.audit_paper_local_frames import run_text
from scripts.program_sources import read_program, read_program_bytes

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/FamilyExtent'


class FamilyExtentTests(unittest.TestCase):
    def test_actual_profiles(self):
        results = audit()['cases']
        self.assertEqual([case['audit']['final_time_ns'] for case in results], [80, 140])
        self.assertEqual(read_program_bytes(ROOT / 'extent80.qec'), read_program_bytes(ROOT / 'extent140.qec'))

    def test_frame_cannot_fit_a_shortened_machine(self):
        for latency in [80, 140]:
            text = read_program(ROOT / f'extent{latency}.sysprog').replace('\r\n', '\n')
            with self.assertRaises(VMError):
                run_text(machine_field(text, 'pauli_frame_update_ns', latency + 1))

    def test_call_scalar_controls_physical_address(self):
        text = read_program(ROOT / 'extent80.sysprog').replace('\r\n', '\n')
        old = 'call touchSized(2, 0)'
        self.assertEqual(text.count(old), 1)
        with self.assertRaises(VMError) as caught:
            run_text(text.replace(old, 'call touchSized(4, 0)'))
        self.assertEqual(caught.exception.info['code'], 'REGISTER_BOUNDS')


if __name__ == '__main__':
    unittest.main()
