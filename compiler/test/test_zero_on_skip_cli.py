"""Scoped zero-record contracts through public OCaml commands and the native VM."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from ftq_vm.symbolic import build, run

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / 'compiler/_build_three_paper_preflight/default'
WRITER = Path(os.environ.get('ZERO_RECORD_EXE', BIN / 'test/zero_on_skip.exe'))
PREPARE = Path(os.environ.get('PREPARE_QEC_BIN', ROOT / 'compiler/_build_three_paper_pipeline/default/bin/prepare_qec.exe'))
SYSTEM = Path(os.environ.get('QEC_SYS', BIN / 'bin/qec_sys.exe'))


@unittest.skipUnless(all(p.is_file() for p in [WRITER, PREPARE, SYSTEM]), 'build the three OCaml test/CLI executables')
class ZeroRecordCliTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='formalrv_zero_record_')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        subprocess.run([str(WRITER), str(cls.directory)], check=True, capture_output=True, timeout=30)
        cls.vm = build()

    def check_case(self, name):
        path = lambda suffix: self.directory / (name + suffix)
        before = path('.qppm').read_bytes()
        command = [str(PREPARE), str(path('.qppm')), '--code', 'surface', '--distance', '3',
                   '--zero-on-skip', 'owner:write', '-o', str(path('.compiled.qec'))]
        result = subprocess.run(command, capture_output=True, text=True, encoding='utf-8', timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('compilation assumption', result.stderr)
        self.assertEqual(path('.qppm').read_bytes(), before)
        self.assertEqual(path('.compiled.qec').read_bytes(), path('.qec').read_bytes())
        result = subprocess.run([str(SYSTEM), str(path('.compiled.qec')), '--machine', str(path('.machine')),
                                 '--system-spec', str(path('.sysspec')), '-o', str(path('.sysprog'))],
                                capture_output=True, text=True, encoding='utf-8', timeout=60)
        self.assertEqual(result.returncode, 0, result.stderr)
        report, code = run(path('.sysprog'), self.vm, validate_resources=True)
        self.assertEqual(code, 0, report)
        self.assertTrue(report['full_resource_validation'], report)
        self.assertNotIn(b'#', path('.sysprog').read_bytes())

    def test_conditional_record(self):
        self.check_case('zero_on_skip')

    def test_source_flag_overwrite_preserves_saved_guard(self):
        self.check_case('zero_on_skip_rewritten_flag')


if __name__ == '__main__':
    unittest.main()
