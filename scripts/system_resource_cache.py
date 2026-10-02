"""Reuse an audited Lean artifact only when its entire input closure is identical.

Timestamps are not evidence of changed contents. This cache is an optional hint
from a saved successful audit; it never replaces the final independent import.
Missing files, changed source, changed imported artifacts, changed external
inputs, or a changed toolchain all invalidate reuse.
"""
import hashlib
import json
from pathlib import Path
try:
    from .program_sources import is_stage_folder, read_program_bytes
except ImportError:
    from program_sources import is_stage_folder, read_program_bytes


class AuditProofCache:
    def __init__(self, root, audit_path, source_inputs=None):
        self.root = Path(root).resolve()
        self.path = Path(audit_path).resolve()
        snapshot = self.path.read_bytes()
        self.snapshot_digest = hashlib.sha256(snapshot).hexdigest()
        audit = json.loads(snapshot.decode('utf-8'))
        if audit.get('status') != 'PASS':
            raise ValueError('proof cache requires a successful audit snapshot')
        self.hashes = {key.replace('\\', '/'): value
                       for key, value in audit['inputs_sha256'].items()}
        self.proofs = audit['proofs']
        self.source_inputs = source_inputs or {}
        self._digests = {}
        # Bind the input catalog too. Removing an external input from today's
        # catalog must not silently make an old proof eligible for reuse.
        self.input_catalog = None
        for key in self.hashes:
            path = self.root / key
            if path.suffix == '.json' and self.file_matches(path):
                try:
                    catalog = json.loads(path.read_text(encoding='utf-8'))
                    # A new proof module can introduce a new input without
                    # invalidating an unchanged, previously audited library.
                    # Never permit added inputs on a module in the old closure,
                    # removal of an old entry, or a change to its input paths.
                    extension = (isinstance(catalog, dict) and bool(catalog) and
                        all(isinstance(paths, list) and self.source_inputs.get(name) == paths
                            for name, paths in catalog.items()) and
                        all(name.replace('.', '/') + '.lean' not in self.hashes
                            for name in self.source_inputs.keys() - catalog.keys()))
                    if catalog == self.source_inputs or extension:
                        self.input_catalog = path
                        break
                except (OSError, ValueError):
                    pass

    def file_matches(self, path):
        path = Path(path).resolve()
        try:
            key = path.relative_to(self.root).as_posix()
            stat = path.stat()
        except (ValueError, OSError):
            return False
        expected = self.hashes.get(key)
        if expected is None:
            return False
        if is_stage_folder(path):
            # a stage folder's own stamp misses in-place member edits: hash its joined text every time
            return hashlib.sha256(read_program_bytes(path)).hexdigest() == expected
        stamp = (stat.st_mtime_ns, stat.st_ctime_ns, stat.st_size)
        cached = self._digests.get(path)
        if cached is None or cached[0] != stamp:
            with path.open('rb') as stream:
                actual = hashlib.file_digest(stream, 'sha256').hexdigest()
            self._digests[path] = stamp, actual
        return self._digests[path][1] == expected

    def module_matches(self, module):
        if self.input_catalog is None or not self.file_matches(self.input_catalog):
            return False
        try:
            if hashlib.sha256(self.path.read_bytes()).hexdigest() != self.snapshot_digest:
                return False
        except OSError:
            return False
        if not self.file_matches(self.root / 'lean-toolchain'):
            return False
        # Revisit the closure on every call: another build may have replaced a
        # dependency since an earlier lookup. Only file digests are memoized.
        checked, active = {}, set()

        def visit(name):
            if name in checked:
                return checked[name]
            if name in active:
                return False
            active.add(name)
            relative = Path(*name.split('.'))
            source = (self.root / relative).with_suffix('.lean')
            artifact = (self.root / '.lake/build/lib/lean' / relative).with_suffix('.olean')
            files = [source, artifact] + [self.root / item
                for item in self.source_inputs.get(name, [])]
            valid = all(self.file_matches(path) for path in files)
            if valid:
                for line in source.read_text(encoding='utf-8-sig').splitlines():
                    if line.startswith('import '):
                        for child in line[7:].split():
                            if child.startswith('FormalRV.') and not visit(child):
                                valid = False
            active.remove(name)
            checked[name] = valid
            return valid

        return visit(module)
