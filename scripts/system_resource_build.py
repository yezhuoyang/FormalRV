"""Build saved resource-proof phases in dependency order, then check their freshness.

The JSON manifest maps Lean module names to build logs, relative to the repository root.
Only stale modules and their dependants are rebuilt. This prepares inputs for an audit;
it does not replace the independent import, source binding, or VM checks.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import shutil
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

try:
    from .system_resource_audit import BAD, CLEAN, ProofInputs, digest
    from .system_resource_cache import AuditProofCache
except ImportError:
    from system_resource_audit import BAD, CLEAN, ProofInputs, digest
    from system_resource_cache import AuditProofCache


def build_plan(root, modules, source_inputs=None, cache=None):
    root = Path(root)
    source_inputs = source_inputs or {}
    visited, active, dirty, pending = {}, set(), set(), []

    def visit(module):
        if module in visited:
            return visited[module]
        assert module not in active, ('cyclic Lean import', module)
        active.add(module)
        relative = Path(*module.split('.'))
        source = (root / relative).with_suffix('.lean')
        artifact = (root / '.lake/build/lib/lean' / relative).with_suffix('.olean')
        latest = source.stat().st_mtime_ns
        for path in source_inputs.get(module, []):
            latest = max(latest, (root / path).stat().st_mtime_ns)
        child_dirty = False
        for line in source.read_text(encoding='utf-8-sig').splitlines():
            if line.startswith('import '):
                for child in line[7:].split():
                    if child.startswith('FormalRV.'):
                        latest = max(latest, visit(child))
                        child_dirty = child_dirty or child in dirty
        artifact_time = artifact.stat().st_mtime_ns if artifact.exists() else 0
        log_stale = False
        if isinstance(modules, dict) and module in modules:
            log = root / modules[module]
            if not log.exists():
                log_stale = True
            else:
                output = log.read_text(encoding='utf-8')
                log_stale = ((log.stat().st_mtime_ns < artifact_time and
                    not (cache and cache.module_matches(module) and cache.file_matches(log))) or
                    not output.rstrip().endswith('ExitCode=0') or bool(BAD.search(output)))
        # Fresh artifacts do not need a cache exemption. A closure check walks
        # every transitive dependency, so asking for one on every already-fresh
        # module turns a large library scan into repeated overlapping traversals.
        stale = child_dirty or artifact_time < latest
        reusable = stale and cache is not None and cache.module_matches(module)
        if (stale and not reusable) or log_stale:
            pending.append((module, source, artifact))
            dirty.add(module)
        # A cache hit certifies the actual imported bytes despite newer input
        # timestamps. Its callers depend on this artifact, not on those timestamps.
        # Propagating the latter would needlessly rebuild new callers which are
        # absent from the old audit, even though their imported module is unchanged.
        visited[module] = max(latest, artifact_time) if module in dirty else artifact_time
        active.remove(module)
        return visited[module]

    for module in modules:
        assert module.startswith('FormalRV.'), ('expected project module', module)
        visit(module)
    return pending


def refresh(root, logs, timeout=1800, jobs=1, source_inputs=None, reuse_audit=None):
    root = Path(root).resolve()
    scratch = root / 'compiler/_scratch/resource-review'
    scratch.mkdir(parents=True, exist_ok=True)
    cache = AuditProofCache(root, reuse_audit, source_inputs) if reuse_audit else None
    pending = build_plan(root, logs, source_inputs, cache)
    print(f'{len(pending)} stale Lean modules', flush=True)
    assert jobs > 0, 'build worker count must be positive'
    if pending:
        # Resolve Lake's dependency search paths once for the whole build. Re-running
        # workspace/package discovery for every saved phase dominates short proof builds.
        result = subprocess.run(['lake', 'env', sys.executable, '-c',
            'import json,os; print(json.dumps(dict(os.environ)))'], cwd=root,
            capture_output=True, text=True, encoding='utf-8', timeout=120)
        assert result.returncode == 0, result.stderr
        environment = json.loads(result.stdout)
        environment['LEAN_NUM_THREADS'] = '1'
        lean = shutil.which('lean', path=environment['PATH'])
        assert lean, 'Lake did not supply a Lean executable'

    def build(item):
        module, source, artifact = item
        # A source edited after Lean read it can still predate the resulting artifact.
        # Timestamps alone cannot detect that race. Freeze the actual local inputs as
        # well as imported artifacts, and never publish a successful log if they change.
        watched = {source}
        watched.update(root / path for path in (source_inputs or {}).get(module, []))
        for line in source.read_text(encoding='utf-8-sig').splitlines():
            if line.startswith('import '):
                watched.update((root / '.lake/build/lib/lean' / Path(*child.split('.')))
                    .with_suffix('.olean') for child in line[7:].split()
                    if child.startswith('FormalRV.'))
        before = {path: digest(path) for path in watched}
        logfile = root / logs.get(module, scratch / ('refresh-' + module.replace('.', '-') + '.log'))
        logfile.parent.mkdir(parents=True, exist_ok=True)
        artifact.parent.mkdir(parents=True, exist_ok=True)
        print('BUILD ' + module, flush=True)
        started = time.perf_counter()
        # A cached root may have lost only its build log. Check its audited
        # declarations in Lean again, without re-elaborating its implementation.
        reused = bool(cache and cache.module_matches(module) and module in cache.proofs)
        if reused:
            watched.add(artifact)
            watched.add(cache.path)
            before = {path: digest(path) for path in watched}
            declarations = cache.proofs[module]
            assert declarations and len(set(declarations)) == len(declarations)
            probe = scratch / ('reuse-' + module.replace('.', '-') + '.lean')
            probe.write_text('\n'.join(['import ' + module, 'set_option Elab.async false'] +
                ['#verify_clean ' + name for name in declarations]) + '\n', encoding='utf-8')
            command = [lean, '--tstack=65536', '-M4000', str(probe)]
        else:
            command = [lean, '--tstack=65536', '-M4000', '-o', str(artifact), str(source)]
        with logfile.open('w', encoding='utf-8') as output:
            result = subprocess.run(command, cwd=root, stdout=output,
                stderr=subprocess.STDOUT, env=environment, timeout=timeout)
        output = logfile.read_text(encoding='utf-8')
        if reused:
            assert CLEAN.findall(output) == declarations, ('cached import mismatch', module)
        assert result.returncode == 0 and not BAD.search(output), (module, output[-6000:])
        assert before == {path: digest(path) for path in watched}, (
            'proof inputs changed during compilation', module)
        with logfile.open('a', encoding='utf-8') as output:
            output.write('\nExitCode=0\n')
        print(f'PASS {module} ({time.perf_counter() - started:.3f}s)', flush=True)

    # Separate saved phases often share a foundation but do not depend on each other.
    # Never start a parent until every stale direct dependency has finished successfully.
    todo = {item[0]: item for item in pending}
    dependencies = {}
    for module, source, _ in pending:
        dependencies[module] = {child for line in source.read_text(encoding='utf-8-sig').splitlines()
            if line.startswith('import ') for child in line[7:].split() if child in todo}
    done, running = set(), {}
    with ThreadPoolExecutor(max_workers=jobs) as executor:
        while todo or running:
            ready = [name for name in todo if dependencies[name] <= done]
            for name in ready[:jobs - len(running)]:
                running[executor.submit(build, todo.pop(name))] = name
            assert running, ('cyclic or incomplete build graph', list(todo))
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                future.result()
                done.add(running.pop(future))
    # Detect a source or child rebuilt concurrently after its parent was built.
    inputs = ProofInputs(root, source_inputs, reuse_audit)
    for module in logs:
        inputs.dependency(module)
    return len(pending)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--roots-json', type=Path, required=True)
    parser.add_argument('--list', action='store_true')
    parser.add_argument('--timeout-seconds', type=int, default=1800)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--inputs-json', type=Path)
    parser.add_argument('--reuse-audit', type=Path,
                        help='Saved PASS audit whose identical input closures may be reused')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    logs = json.loads(args.roots_json.read_text(encoding='utf-8'))
    source_inputs = json.loads(args.inputs_json.read_text(encoding='utf-8')) if args.inputs_json else {}
    if args.list:
        cache = AuditProofCache(root, args.reuse_audit, source_inputs) if args.reuse_audit else None
        print(json.dumps([item[0] for item in build_plan(root, logs, source_inputs, cache)], indent=2))
    else:
        refresh(root, logs, args.timeout_seconds, args.jobs, source_inputs, args.reuse_audit)


if __name__ == '__main__':
    main()
