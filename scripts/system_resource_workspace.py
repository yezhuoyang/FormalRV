"""Freeze a small private workspace for a resource-proof dependency closure.

Sources and existing artifacts are copied, never linked to mutable project build
outputs. Lake packages are attached separately; the caller must provide that path
before building. The ordinary build/audit gates still validate every dependency.
This snapshot is isolation, not proof certification or a freshness exemption.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import shutil
import time

from system_resource_audit import digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--roots-json', type=Path, required=True)
    parser.add_argument('--inputs-json', type=Path, required=True)
    parser.add_argument('--reuse-audit', type=Path, required=True)
    parser.add_argument('--destination', type=Path, required=True)
    parser.add_argument('--evidence', type=Path, action='append', default=[])
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    target = args.destination.resolve()
    assert target != root and root in target.parents, 'snapshot must be a new repository subdirectory'
    assert not target.exists(), 'refusing to overwrite an existing snapshot'
    started = time.monotonic()
    roots = json.loads(args.roots_json.read_text(encoding='utf-8'))
    inputs = json.loads(args.inputs_json.read_text(encoding='utf-8'))
    cache = json.loads(args.reuse_audit.read_text(encoding='utf-8'))
    assert cache['status'] == 'PASS'
    modules, source_paths, artifacts = set(), set(), set()

    def visit(module):
        if not module.startswith('FormalRV.') or module in modules:
            return
        modules.add(module)
        relative = Path(*module.split('.'))
        source = relative.with_suffix('.lean')
        source_paths.add(source)
        source_paths.update(Path(path) for path in inputs.get(module, []))
        for line in (root / source).read_text(encoding='utf-8-sig').splitlines():
            if line.startswith('import '):
                for child in line[7:].split():
                    visit(child)
        prefix = root / '.lake/build/lib/lean' / relative
        artifacts.update(path.relative_to(root) for path in prefix.parent.glob(prefix.name + '.*')
                         if path.is_file())

    for module in roots:
        visit(module)
    source_paths.update(Path(name) for name in ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain'])
    source_paths.update(path.relative_to(root) for path in (root / 'scripts').glob('system_resource_*.py'))
    source_paths.update(path.resolve().relative_to(root) for path in
                        [args.roots_json, args.inputs_json, args.reuse_audit])
    # Preserve matching input catalogs so the existing content-addressed cache
    # can validate its own original dependency/input declarations.
    for name in cache['inputs_sha256']:
        path = root / name
        if path.suffix == '.json' and path.is_file() and path.stat().st_size < 2000000:
            source_paths.add(Path(name))
    for evidence in args.evidence:
        source_paths.add(evidence.resolve().relative_to(root))
        if evidence.suffix == '.json':
            report = json.loads(evidence.read_text(encoding='utf-8'))
            source_paths.update(Path(name) for name in report.get('inputs_sha256', {})
                                if Path(name).suffix in {'.qec', '.machine', '.sysspec', '.sysprog', '.py'})
    # Successful target logs can be retained; missing/new logs are rebuilt.
    source_paths.update(Path(log) for log in roots.values() if (root / log).exists())
    before = {path.as_posix(): digest(root / path) for path in source_paths}
    target.mkdir()
    (target / '.gitignore').write_text('*\n', encoding='utf-8')
    for relative in sorted(source_paths):
        output = target / relative
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(root / relative, output)
        assert digest(output) == before[relative.as_posix()], ('input changed while copied', relative)
    copied = {}
    for relative in sorted(artifacts):
        source, output = root / relative, target / relative
        output.parent.mkdir(parents=True, exist_ok=True)
        # A concurrent compiler may atomically replace this file. Retry a bounded
        # number of times, without modifying or locking its original output.
        for attempt in range(3):
            try:
                old = digest(source)
                shutil.copy2(source, output)
                if old == digest(output) == digest(source):
                    copied[relative.as_posix()] = old
                    break
            except FileNotFoundError:
                pass
        else:
            raise RuntimeError('unstable imported artifact: ' + str(relative))
    assert before == {path.as_posix(): digest(root / path) for path in source_paths}, 'source changed during snapshot'
    report = dict(status='COPIED_NOT_CERTIFIED', created_at=datetime.now(timezone.utc).isoformat(),
        origin=str(root), destination=str(target), modules=sorted(modules), sources_sha256=before,
        initial_artifacts_sha256=copied, seconds=time.monotonic()-started)
    (target / 'SNAPSHOT.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'destination', 'seconds']}))
    print(f'{len(modules)} modules; attach .lake/packages before the ordinary build and audit')


if __name__ == '__main__':
    main()
