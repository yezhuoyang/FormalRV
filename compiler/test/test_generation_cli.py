"""Executable generation checks in an isolated source tree, never proof inputs."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BINARY = Path(os.environ.get('PROGC_BIN', ROOT / 'compiler/_build_resource_continuation/default/bin/main.exe'))
PREPARE = BINARY.with_name('prepare_qppm.exe')


@unittest.skipUnless(BINARY.is_file() and PREPARE.is_file(), 'build main and prepare_qppm; set PROGC_BIN')
class GenerationCliTests(unittest.TestCase):
    def setUp(self):
        # The default CLI locates the verified normalizer through its repository
        # ancestor. Keep this isolated source tree under scratch so that the real
        # service is exercised without disabling normalization or copying caches.
        scratch = ROOT / 'compiler/_scratch'
        scratch.mkdir(exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(prefix='generation-test-', dir=scratch)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.folder = self.root / 'FormalRV/Examples/GenerationTest'
        self.folder.mkdir(parents=True)
        # The ex_ convention uses the subject name for the authored file.
        self.source = self.folder / 'GenerationTest.prog'
        self.source.write_text('program[q: 1, c: 0]:\n  H(0)\n', encoding='utf-8')
        self.stored = self.folder / 'ex_GenerationTest.qppm'

    def invoke(self, binary, *args):
        return subprocess.run([str(binary), *map(str, args)], cwd=self.root,
                              capture_output=True, text=True, encoding='utf-8', timeout=15)

    def generate(self, target):
        result = self.invoke(PREPARE, 'ex_GenerationTest', '-o', target)
        self.assertEqual(result.returncode, 0, result.stderr)
        return target.read_bytes()

    def test_repeated_generation_preserves_canonical_input(self):
        self.stored.write_bytes(b'PROOF INPUT\n')
        first = self.generate(self.root / 'first.qppm')
        second = self.generate(self.root / 'second.qppm')
        self.assertEqual(first, second)
        self.assertNotIn(b'#', first)
        self.assertEqual(self.stored.read_bytes(), b'PROOF INPUT\n')

    def test_check_exit_status_and_line_ending_contract(self):
        # main's default verified-normalization mode is a distinct rendering
        # from prepare_qppm's raw review candidate. Compare like with like.
        generated = self.invoke(BINARY, 'progc', '--out', self.root, 'ex_GenerationTest')
        self.assertEqual(generated.returncode, 0, generated.stderr)
        self.stored.write_bytes((self.root / 'ex_GenerationTest.qppm').read_bytes())
        good = self.invoke(BINARY, 'progc', '--check', 'ex_GenerationTest')
        self.assertEqual(good.returncode, 0, good.stderr)
        self.stored.write_bytes(self.stored.read_bytes().replace(b'\n', b'\r\n'))
        self.assertEqual(self.invoke(BINARY, 'progc', '--check', 'ex_GenerationTest').returncode, 0)
        self.stored.write_bytes(b'STALE ARTIFACT\n')
        bad = self.invoke(BINARY, 'progc', '--check', 'ex_GenerationTest')
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn('DIFFERS', bad.stdout)
        self.assertIn('stored:', bad.stdout)
        self.assertEqual(self.stored.read_bytes(), b'STALE ARTIFACT\n')

    def test_missing_artifact_and_refused_source_fail(self):
        missing = self.invoke(BINARY, 'progc', '--check', 'ex_GenerationTest')
        self.assertNotEqual(missing.returncode, 0)
        self.assertIn('NO ARTIFACT', missing.stdout)
        self.source.write_text('not a program\n', encoding='utf-8')
        refused = self.invoke(BINARY, 'progc', '--check', 'ex_GenerationTest')
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn('REFUSED', refused.stdout)

    def test_generation_failure_preserves_existing_destination(self):
        target = self.root / 'candidate.qppm'
        target.write_bytes(b'EXISTING\n')
        self.source.write_text('use absent.prog\n', encoding='utf-8')
        result = self.invoke(PREPARE, 'ex_GenerationTest', '-o', target)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(target.read_bytes(), b'EXISTING\n')

    def test_included_source_changes_are_not_hidden_by_unchanged_root(self):
        include = self.folder / 'parameters.prog'
        include.write_text('params oldParameter\n', encoding='utf-8')
        self.source.write_text('use parameters.prog\nprogram[q: 1, c: 0]:\n  H(0)\n', encoding='utf-8')
        root_before = self.source.read_bytes()
        first = self.generate(self.root / 'before.qppm')
        include.write_text('params newParameter\n', encoding='utf-8')
        second = self.generate(self.root / 'after.qppm')
        self.assertEqual(self.source.read_bytes(), root_before)
        self.assertIn(b'oldParameter', first)
        self.assertIn(b'newParameter', second)
        self.assertNotEqual(first, second)

    def test_explicit_source_matches_named_unit_and_relative_include(self):
        include = self.folder / 'parameters.prog'
        include.write_text('params includedParameter\n', encoding='utf-8')
        self.source.write_text('use parameters.prog\nprogram[q: 1, c: 0]:\n  H(0)\n', encoding='utf-8')
        before = self.source.read_bytes(), include.read_bytes()
        named = self.generate(self.root / 'named.qppm')
        output = self.root / 'path.qppm'
        result = self.invoke(PREPARE, '--source', self.source, '-o', output)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(output.read_bytes(), named)
        self.assertEqual((self.source.read_bytes(), include.read_bytes()), before)

    def test_explicit_source_failure_preserves_destination(self):
        output = self.root / 'kept.qppm'
        output.write_bytes(b'EXISTING\n')
        for source in (self.root / 'missing.prog', self.root / 'wrong.qppm'):
            with self.subTest(source=source):
                result = self.invoke(PREPARE, '--source', source, '-o', output)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(output.read_bytes(), b'EXISTING\n')

    def test_explicit_source_path_can_contain_spaces(self):
        source = self.root / 'review candidate.prog'
        source.write_bytes(self.source.read_bytes())
        output = self.root / 'review output.qppm'
        result = self.invoke(PREPARE, '--source', source, '-o', output)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(output.read_bytes(), self.generate(self.root / 'named.qppm'))


if __name__ == '__main__':
    unittest.main()
