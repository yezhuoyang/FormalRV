"""Public QPPM compilation with exact external code declarations."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BINARY = Path(os.environ.get('PREPARE_QEC_BIN', ROOT / 'compiler/_build_three_paper_pipeline/default/bin/prepare_qec.exe'))
DECLARATION = 'codes:\n  Custom [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n'


@unittest.skipUnless(BINARY.is_file(), 'build prepare_qec; set PREPARE_QEC_BIN')
class ExternalCodeTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.source = self.root / 'input.qppm'
        self.source.write_text('program[q: 1, c: 1]:\n  measure X data[0] -> c[0]\n', encoding='utf-8')
        self.catalog_source = self.root / 'catalog.qppm'
        self.catalog_source.write_text(DECLARATION + self.source.read_text(), encoding='utf-8')
        self.catalog = self.root / 'catalog.qec'
        self.invoke(self.catalog_source, self.catalog, success=True)
        self.output = self.root / 'output.qec'

    def invoke(self, source, output, *options, success=False):
        result = subprocess.run([str(BINARY), str(source), '--code', 'Custom', '--distance', '1',
                                 *map(str, options), '-o', str(output)],
                                capture_output=True, text=True, encoding='utf-8', timeout=30)
        if success:
            self.assertEqual(result.returncode, 0, result.stderr)
        return result

    def test_external_definition_matches_embedded_definition_without_editing_source(self):
        before = self.source.read_bytes()
        self.invoke(self.source, self.output, '--codes-from', self.catalog, success=True)
        self.assertEqual(self.output.read_bytes(), self.catalog.read_bytes())
        self.assertEqual(self.source.read_bytes(), before)
        self.assertNotIn(b'#', self.output.read_bytes())

    def test_identical_definition_can_be_shared(self):
        self.invoke(self.catalog_source, self.output, '--codes-from', self.catalog,
                    '--codes-from', self.catalog, success=True)
        self.assertEqual(self.output.read_bytes(), self.catalog.read_bytes())

    def test_conflicting_definition_refuses_and_preserves_target(self):
        self.catalog_source.write_text(DECLARATION.replace('logX[0] X[0]', 'logX[0] -X[0]') +
                                       self.source.read_text(), encoding='utf-8')
        self.output.write_bytes(b'EXISTING\n')
        result = self.invoke(self.catalog_source, self.output, '--codes-from', self.catalog)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('conflicting external code declaration', result.stderr)
        self.assertEqual(self.output.read_bytes(), b'EXISTING\n')

    def test_missing_catalog_and_duplicate_options_preserve_target(self):
        for options in [('--codes-from', self.root / 'missing.qec'), ('--distance', '2')]:
            self.output.write_bytes(b'EXISTING\n')
            result = self.invoke(self.source, self.output, *options)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(self.output.read_bytes(), b'EXISTING\n')


if __name__ == '__main__':
    unittest.main()
