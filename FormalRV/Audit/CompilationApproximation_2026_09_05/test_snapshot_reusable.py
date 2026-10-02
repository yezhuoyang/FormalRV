"""Regression controls for external-input invalidation in the isolated Lean build."""

import contextlib
import importlib.util
import io
import json
import shutil
import tempfile
import unittest
from pathlib import Path


class SnapshotInputs(unittest.TestCase):
    def setUp(self):
        script = Path(__file__).with_name("snapshot_reusable.py")
        spec = importlib.util.spec_from_file_location("snapshot_under_test", script)
        self.module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.module)
        self.temp_parent = Path(tempfile.gettempdir()).resolve()
        self.task_root = Path(tempfile.mkdtemp(prefix="formalrv-snapshot-")).resolve()
        self.assertEqual(self.task_root.parent, self.temp_parent)
        self.main = self.task_root / "main"
        self.private = self.task_root / "private"
        self.audit = self.main / "audit"
        self.audit.mkdir(parents=True)
        self.private.mkdir()
        self.module.ROOT = self.main
        self.module.AUDIT = self.audit
        self.module.TARGET = "FormalRV.Test.Reader"
        self.module.SUPPLEMENTARY = ["scripts/EmitQppmExamples.lean"]
        (self.audit / "ComplicatedPrograms.sources.json").write_text('{"files": {}}')
        self.write("scripts/EmitQppmExamples.lean", "-- no supplementary inputs\n")
        self.write("FormalRV/Test/Reader.lean",
                   'import FormalRV.Test.Other\ndef path := "FormalRV/Test/source.prog"\n')
        self.write("FormalRV/Test/Other.lean",
                   'def path := "FormalRV/Test/other.qppm"\n')
        self.write("FormalRV/Test/source.prog", 'use "child.prog"\nprogram:\n  skip\n')
        self.write("FormalRV/Test/child.prog", "# first child\n")
        self.write("FormalRV/Test/other.qppm", "# independent input\n")

    def tearDown(self):
        # Verify the exact task-created temporary target before recursive cleanup.
        target = self.task_root.resolve(strict=True)
        self.assertEqual(target.parent, self.temp_parent)
        self.assertTrue(target.name.startswith("formalrv-snapshot-"))
        shutil.rmtree(target)

    def write(self, relative, text):
        path = self.main / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def snapshot(self):
        with contextlib.redirect_stdout(io.StringIO()):
            self.module.snapshot(self.private)
        return json.loads((self.audit / "ReusableCompilation.sources.json").read_text())

    def verify(self):
        with contextlib.redirect_stdout(io.StringIO()):
            return self.module.verify()

    def test_transitive_input_invalidates_only_its_reader(self):
        first = self.snapshot()
        reader = "FormalRV/Test/Reader.lean"
        other = "FormalRV/Test/Other.lean"
        self.assertIn("FormalRV/Test/child.prog", first["reader_external_inputs"][reader]["inputs"])
        self.assertEqual(self.verify(), 0)
        original_lean = (self.main / reader).read_bytes()
        self.write("FormalRV/Test/child.prog", "# changed child\n")
        self.assertEqual(self.verify(), 1)
        second = self.snapshot()
        self.assertNotEqual(first["files"][reader]["private_sha256"],
                            second["files"][reader]["private_sha256"])
        self.assertEqual(first["files"][other]["private_sha256"],
                         second["files"][other]["private_sha256"])
        self.assertEqual((self.main / reader).read_bytes(), original_lean)
        self.assertEqual(self.verify(), 0)

    def test_unchanged_snapshot_preserves_cache_and_private_tampering_is_detected(self):
        first = self.snapshot()
        second = self.snapshot()
        self.assertEqual(first["files"], second["files"])
        self.assertEqual(len(second["reused_reader_stamps"]), 2)
        reader = self.private / "FormalRV/Test/Reader.lean"
        reader.write_bytes(reader.read_bytes() + b"\n-- unexpected edit\n")
        self.assertEqual(self.verify(), 1)
        self.snapshot()
        self.assertEqual(self.verify(), 0)

    def test_removed_historical_extra_is_reported_but_missing_import_still_fails(self):
        removed = "FormalRV/Test/Removed.lean"
        (self.audit / "ComplicatedPrograms.sources.json").write_text(
            json.dumps({"files": {removed: {}}}))
        manifest = self.snapshot()
        self.assertEqual(manifest["removed_historical_inputs"], [removed])
        self.assertNotIn(removed, manifest["files"])
        self.write("FormalRV/Test/Other.lean", "import FormalRV.Test.Removed\n")
        with self.assertRaises(FileNotFoundError):
            self.snapshot()

    def test_separate_spec_and_its_program_invalidate_reader(self):
        reader = "FormalRV/Test/Reader.lean"
        spec = "FormalRV/Test/source.spec"
        child = "FormalRV/Test/child.prog"
        self.write(reader, 'def path := "FormalRV/Test/source.spec"\n')
        self.write(spec, 'use "child.prog"\nspec program:\n  requires 0 = 0\n')
        first = self.snapshot()
        self.assertEqual(first["reader_external_inputs"][reader]["inputs"], [child, spec])
        self.write(spec, 'use "child.prog"\nspec program:\n  requires 0 = 1\n')
        self.assertEqual(self.verify(), 1)
        second = self.snapshot()
        self.assertNotEqual(first["files"][reader]["private_sha256"],
                            second["files"][reader]["private_sha256"])
        self.write(child, "# changed program used by the separate spec\n")
        third = self.snapshot()
        self.assertNotEqual(second["files"][reader]["private_sha256"],
                            third["files"][reader]["private_sha256"])
        from validate_checked_calls import target_closure
        closure, unresolved = target_closure(self.private, self.module.TARGET)
        self.assertTrue({reader, spec, child}.issubset(closure))
        self.assertEqual(unresolved, set())

    def test_missing_separate_spec_is_reported(self):
        spec = "FormalRV/Test/missing.spec"
        self.write("FormalRV/Test/Reader.lean", f'def path := "{spec}"\n')
        manifest = self.snapshot()
        self.assertEqual(manifest["unresolved_literal_paths"], [spec])


if __name__ == "__main__":
    unittest.main()
