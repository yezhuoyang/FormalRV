"""Admission-cache controls: identical bytes may be reused; changed inputs may not."""
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest

from scripts.system_resource_cache import AuditProofCache
from scripts.system_resource_build import build_plan


class AuditCacheTests(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)
        self.root = Path(self.folder.name)
        self.parent = 'FormalRV.CacheParent'
        self.child = 'FormalRV.CacheChild'
        self.files = {
            'lean-toolchain': 'leanprover/lean4:v4.29.1',
            'FormalRV/CacheParent.lean': 'import FormalRV.CacheChild\n',
            'FormalRV/CacheChild.lean': '-- child\n',
            '.lake/build/lib/lean/FormalRV/CacheParent.olean': 'parent artifact',
            '.lake/build/lib/lean/FormalRV/CacheChild.olean': 'child artifact',
            'input.sysprog': 'machine { qubits: 20 total }',
            'inputs.json': json.dumps({self.child: ['input.sysprog']}),
            'parent.log': 'verifier ACCEPTS `FormalRV.CacheParent.valid`\nExitCode=0\n'}
        for name, content in self.files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding='utf-8')
        self.audit = self.root / 'audit.json'
        self.audit.write_text(json.dumps({'status': 'PASS',
            'inputs_sha256': {name: hashlib.sha256((self.root / name).read_bytes()).hexdigest()
                             for name in self.files},
            'proofs': {self.parent: ['FormalRV.CacheParent.valid']}}), encoding='utf-8')
        self.inputs = {self.child: ['input.sysprog']}
        self.cache = AuditProofCache(self.root, self.audit, self.inputs)

    def test_timestamp_only_change_preserves_reuse(self):
        path = self.root / 'FormalRV/CacheChild.lean'
        stat = path.stat()
        os.utime(path, ns=(stat.st_atime_ns, stat.st_mtime_ns + 1000000000))
        self.assertTrue(self.cache.module_matches(self.parent))
        roots = {self.parent: 'parent.log'}
        self.assertTrue(build_plan(self.root, roots, self.inputs))
        self.assertEqual(build_plan(self.root, roots, self.inputs, self.cache), [])

    def test_fresh_build_plan_does_not_rescan_audited_closures(self):
        # Give every artifact a strictly newer timestamp than its inputs and
        # dependencies. No cache exception is needed for this build plan.
        stamp = max((self.root / name).stat().st_mtime_ns for name in self.files)
        for increment, name in enumerate([
            '.lake/build/lib/lean/FormalRV/CacheChild.olean',
            '.lake/build/lib/lean/FormalRV/CacheParent.olean', 'parent.log'], 1):
            os.utime(self.root / name, ns=(stamp, stamp + increment * 1000000000))
        from unittest.mock import patch
        with patch.object(self.cache, 'module_matches',
                          side_effect=AssertionError('unnecessary closure traversal')):
            self.assertEqual(build_plan(self.root, {self.parent: 'parent.log'},
                                        self.inputs, self.cache), [])

    def test_every_transitive_input_invalidates_reuse(self):
        self.assertTrue(self.cache.module_matches(self.parent))
        for name in self.files:
            if name == 'parent.log':
                continue
            with self.subTest(path=name):
                path = self.root / name
                original = path.read_bytes()
                path.write_bytes(original + b' changed')
                self.assertFalse(self.cache.module_matches(self.parent))
                path.write_bytes(original)
                self.assertTrue(self.cache.module_matches(self.parent))

    def test_restored_dependency_does_not_rebuild_new_caller(self):
        caller = 'FormalRV.NewCaller'
        source = self.root / 'FormalRV/NewCaller.lean'
        artifact = self.root / '.lake/build/lib/lean/FormalRV/NewCaller.olean'
        log = self.root / 'caller.log'
        source.write_text('import FormalRV.CacheParent\n', encoding='utf-8')
        artifact.write_text('new caller artifact', encoding='utf-8')
        log.write_text('verifier ACCEPTS `FormalRV.NewCaller.valid`\nExitCode=0\n', encoding='utf-8')
        stamp = max((self.root / name).stat().st_mtime_ns for name in self.files)
        ordered = [
            self.root / '.lake/build/lib/lean/FormalRV/CacheChild.olean',
            self.root / '.lake/build/lib/lean/FormalRV/CacheParent.olean', source, artifact, log]
        for i, path in enumerate(ordered, 1):
            os.utime(path, ns=(stamp, stamp + i * 1000000000))
        # Another build restored identical child bytes after the new caller was built.
        child = ordered[0]
        os.utime(child, ns=(stamp, stamp + 6 * 1000000000))
        self.assertFalse(self.cache.module_matches(caller))
        self.assertTrue(self.cache.module_matches(self.parent))
        self.assertEqual(build_plan(self.root, {caller: 'caller.log'}, self.inputs, self.cache), [])
        # Different bytes must still invalidate both the cached parent and new caller.
        child.write_text('different child artifact', encoding='utf-8')
        os.utime(child, ns=(stamp, stamp + 6 * 1000000000))
        pending = [item[0] for item in build_plan(
            self.root, {caller: 'caller.log'}, self.inputs, self.cache)]
        self.assertIn(self.parent, pending)
        self.assertIn(caller, pending)

    def test_missing_artifact_is_not_a_hit(self):
        (self.root / '.lake/build/lib/lean/FormalRV/CacheChild.olean').unlink()
        self.assertFalse(self.cache.module_matches(self.parent))

    def test_new_external_input_requires_revalidation(self):
        (self.root / 'new.sysprog').write_text('new input', encoding='utf-8')
        cache = AuditProofCache(self.root, self.audit, {self.child: ['new.sysprog']})
        self.assertFalse(cache.module_matches(self.parent))

    def test_omitted_external_input_does_not_bypass_cache_check(self):
        cache = AuditProofCache(self.root, self.audit, {})
        self.assertFalse(cache.module_matches(self.parent))

    def test_new_proof_module_keeps_unchanged_library_cache(self):
        inputs = dict(self.inputs, **{'FormalRV.NewCaller': ['caller.sysprog']})
        cache = AuditProofCache(self.root, self.audit, inputs)
        self.assertTrue(cache.module_matches(self.parent))
        self.assertFalse(cache.module_matches('FormalRV.NewCaller'))

    def test_added_input_on_old_closure_module_invalidates_cache(self):
        inputs = dict(self.inputs, **{self.parent: ['caller.sysprog']})
        cache = AuditProofCache(self.root, self.audit, inputs)
        self.assertFalse(cache.module_matches(self.parent))

    def test_failed_log_requires_fresh_import(self):
        (self.root / 'parent.log').write_text('error: interrupted\n', encoding='utf-8')
        self.assertTrue(self.cache.module_matches(self.parent))
        pending = build_plan(self.root, {self.parent: 'parent.log'}, self.inputs, self.cache)
        self.assertIn(self.parent, [item[0] for item in pending])

    def test_nonpassing_snapshot_is_rejected(self):
        saved = json.loads(self.audit.read_text())
        saved['status'] = 'FAIL'
        self.audit.write_text(json.dumps(saved), encoding='utf-8')
        with self.assertRaises(ValueError):
            AuditProofCache(self.root, self.audit, self.inputs)

    def test_snapshot_replacement_invalidates_existing_cache(self):
        self.assertTrue(self.cache.module_matches(self.parent))
        self.audit.write_text('{}', encoding='utf-8')
        self.assertFalse(self.cache.module_matches(self.parent))


if __name__ == '__main__':
    unittest.main()
