"""Cursor composition must count retired names, separately from live resource peaks."""
from pathlib import Path
import unittest

from ftq_vm.sysprog import VMError
from scripts.vm_audits.audit_cursor_ssa import audit
from scripts.vm_audits.audit_paper_local_frames import run_text
from scripts.program_sources import read_program


class CursorSSATests(unittest.TestCase):
    def test_complete_examples_match_local_widths_and_live_peaks(self):
        self.assertEqual(len(audit()['cases']), 7)

    def test_sequential_calls_cannot_recycle_a_retired_frame(self):
        path = (Path(__file__).resolve().parents[1] /
                'FormalRV/Examples/CallProjection/serial.sysprog')
        text = read_program(path).replace('\r\n', '\n')
        old = '@500 ns  call reserve(2, 1)'
        self.assertEqual(text.count(old), 1)
        with self.assertRaises(VMError) as caught:
            run_text(text.replace(old, '@500 ns  call reserve(2, 0)'))
        self.assertEqual(caught.exception.info['code'], 'SSA_REALLOCATION')
        self.assertEqual(caught.exception.info['time_ns'], 500)


if __name__ == '__main__':
    unittest.main()
