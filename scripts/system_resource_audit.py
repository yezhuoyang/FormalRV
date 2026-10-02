"""Shared fail-closed import gate for local SysProg resource proof audits."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import json
try:
    from .system_resource_cache import AuditProofCache
    from .program_sources import is_stage_folder, read_program_bytes
except ImportError:
    from system_resource_cache import AuditProofCache
    from program_sources import is_stage_folder, read_program_bytes

CLEAN = re.compile(r'verifier ACCEPTS `([^`]+)`')
BAD = re.compile(r'error:|error\(|PANIC|verifier REJECTS|sorryAx|failed to write')


def digest(path):
    if is_stage_folder(path):  # a program stage folder hashes as its joined text, the old file's bytes
        return hashlib.sha256(read_program_bytes(path)).hexdigest()
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def run(root, args, timeout=600):
    result = subprocess.run(list(map(str, args)), cwd=root, capture_output=True,
                            text=True, encoding='utf-8', timeout=timeout,
                            env=dict(os.environ, LEAN_NUM_THREADS='1'))
    output = result.stdout + result.stderr
    assert result.returncode == 0 and not BAD.search(output), output[-6000:]
    return output


class ProofInputs:
    def __init__(self, root, source_inputs=None, reuse_audit=None):
        self.root = Path(root)
        self.watched = {Path(__file__).resolve(), self.root / 'lean-toolchain'}
        self.modules = {}
        self.sources = {}
        self.source_inputs = source_inputs or {}
        self.text_bindings = []
        self.cache = AuditProofCache(root, reuse_audit, source_inputs) if reuse_audit else None
        if self.cache:
            self.watched.update([self.cache.path, Path(__file__).with_name('system_resource_cache.py')])

    def dependency(self, module):
        if module in self.sources:
            return self.sources[module]
        relative = Path(*module.split('.'))
        source = self.root / relative.with_suffix('.lean')
        artifact = self.root / '.lake/build/lib/lean' / relative.with_suffix('.olean')
        latest = source.stat().st_mtime_ns
        self.watched.update([source, artifact])
        for path in self.source_inputs.get(module, []):
            path = self.root / path
            latest = max(latest, path.stat().st_mtime_ns)
            self.watched.add(path)
        for line in source.read_text(encoding='utf-8-sig').splitlines():
            if line.startswith('import '):
                for child in line[7:].split():
                    if child.startswith('FormalRV.'):
                        latest = max(latest, self.dependency(child))
        assert artifact.stat().st_mtime_ns >= latest or (self.cache and self.cache.module_matches(module)), \
            ('stale proof artifact', module)
        # A freshly rebuilt dependency can change private matchers or generated code even
        # when its own source predates the parent. The parent must be newer than that build,
        # not merely newer than the dependency's source file.
        self.sources[module] = artifact.stat().st_mtime_ns
        return self.sources[module]

    def checked(self, module, log):
        artifact_time = self.dependency(module)
        log = Path(log)
        assert log.stat().st_mtime_ns >= artifact_time or (self.cache and
            self.cache.module_matches(module) and self.cache.file_matches(log)), \
            ('stale proof build log', module, str(log))
        output = log.read_text(encoding='utf-8')
        assert output.rstrip().endswith('ExitCode=0'), ('incomplete proof build log', module, str(log))
        assert not BAD.search(output), output[-6000:]
        found = CLEAN.findall(output)
        assert found and len(found) == len(set(found)), module
        self.modules[module] = found
        self.watched.add(log)

    def snapshot(self):
        return {str(path.relative_to(self.root)): digest(path)
                for path in sorted(self.watched)}

    def bind_text(self, declaration, source):
        source = self.root / source
        self.watched.add(source)
        self.text_bindings.append((declaration, source))

    def independent_import(self, path, roots=None):
        available = [name for names in self.modules.values() for name in names]
        assert len(available) == len(set(available))
        declarations = available if roots is None else list(roots)
        assert declarations and len(declarations) == len(set(declarations))
        assert set(declarations) <= set(available), 'an audit root lacks its successful build check'
        path = Path(path)
        bindings, binding_names = [], []
        for index, (declaration, source) in enumerate(self.text_bindings):
            name = f'FormalRV.SystemResourceAuditLive.input_{index}'
            quoted_path = json.dumps(source.relative_to(self.root).as_posix())
            bindings += [f'sys_contract_text {name}_text from {quoted_path}',
                f'theorem {name} : {name}_text = {declaration} := by rfl',
                f'#verify_clean {name}']
            binding_names.append(name)
        path.write_text('\n'.join([f'import {module}' for module in self.modules] +
            ['set_option maxHeartbeats 16000000', 'set_option Elab.async false'] +
            bindings + [f'#verify_clean {name}' for name in declarations]) + '\n', encoding='utf-8')
        output = run(self.root, ['lake', 'env', 'lean', '--tstack=65536', '-M4000', path])
        assert CLEAN.findall(output) == binding_names + declarations
        path.with_suffix('.log').write_text(output + '\nExitCode=0\n', encoding='utf-8')
        return 2 * len(declarations) + len(binding_names)
