"""Outlined preparations retain their caller's physical and record frames."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from ftq_vm.symbolic import build, run
from ftq_vm.sysprog import _execute, _check_lower_claims_on_trace, parse_source


ROOT = Path(__file__).resolve().parents[1]
GENERATOR = Path(os.environ.get('PREPARATION_OUTLINE_TEST_BIN',
    ROOT / 'compiler/_build/default/test/preparation_outline.exe'))


@unittest.skipUnless(GENERATOR.is_file(), 'build the preparation_outline compiler test')
class PreparationFrameTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.directory = tempfile.TemporaryDirectory(prefix='formalrv_preparation_frames_')
        cls.addClassCleanup(cls.directory.cleanup)
        cls.folder = Path(cls.directory.name)
        subprocess.run([str(GENERATOR), str(cls.folder)], cwd=ROOT,
                       check=True, capture_output=True, text=True, timeout=120)
        cls.exe = build()

    def test_nested_guarded_preparations_bound_literal_execution(self):
        paths = sorted(self.folder.glob('*.nested.*.sysprog'))
        self.assertEqual(len(paths), 16)
        for path in paths:
            with self.subTest(case=path.name):
                report, code = run(path, self.exe, validate_resources=True)
                self.assertEqual(code, 0, report)
                literal = _execute(parse_source(path), choose_guard=lambda *_: True,
                                   _lower_claim_checker=_check_lower_claims_on_trace)
                self.assertGreaterEqual(report['peak_qubits_upper_bound'], literal['peak_qubits'])
                self.assertGreaterEqual(report['runtime_upper_bound_ns'], literal['reserved_until_ns'])
                for name, value in literal['service_peaks'].items():
                    self.assertGreaterEqual(report['service_reservations'][name], value)

    def test_omitted_preparation_frame_remains_a_storage_error(self):
        text = (self.folder / 'Steane_baseline.nested.outlined.sysprog').read_text()
        good = 'call prepareYReturn(rv_pabase, rv_synbase)'
        self.assertIn(good, text)
        path = self.folder / 'missing_frame.sysprog'
        path.write_text(text.replace(good, 'call prepareYReturn(0, rv_synbase)', 1))
        report, code = run(path, self.exe, validate_resources=True)
        self.assertEqual(code, 2, report)
        self.assertEqual(report['code'], 'GUARD_RETURNS_STORAGE', report)


if __name__ == '__main__':
    unittest.main()
