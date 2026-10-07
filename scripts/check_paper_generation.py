"""Read-only OCaml reproduction check for the three canonical paper QPPM files.

The compiler's older --check command can report DIFFERS while returning zero.
This wrapper requires three explicit OK verdicts and fails on any difference.
It never overwrites a proof input to manufacture a passing comparison.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

try:
    from program_sources import is_stage_folder, read_program_bytes
except ImportError:  # imported as `scripts.check_paper_generation` (scripts/vm_audits/audit_ge2021_data_capacity.py)
    from scripts.program_sources import is_stage_folder, read_program_bytes

ROOT = Path(__file__).resolve().parents[1]
PAPERS = [('GidneyEkera2021', 'GE2021'), ('Gidney2025', 'Gidney2025'),
          ('CainXu2026', 'CainXu2026')]


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def source_closure(path, seen=None):
    """Bind every transitive `use`, with the same relative-first lookup as progc."""
    seen = {} if seen is None else seen
    path = path.resolve()
    if path in seen:
        return seen
    seen[path] = digest(path)
    for target in re.findall(r'^\s*use\s+([^\r\n]+)', read_program_bytes(path).decode('utf-8-sig'), re.M):
        child = path.parent / target.strip()
        if not (child.is_file() or is_stage_folder(child)):
            child = ROOT / target.strip()
        source_closure(child, seen)
    return seen


def compare_files(stored, generated):
    before, after = read_program_bytes(stored), generated.read_bytes()
    a, b = before.decode('utf-8-sig').splitlines(), after.decode('utf-8-sig').splitlines()
    first = next((i for i, (x, y) in enumerate(zip(a, b), 1) if x != y), None)
    if first is None and len(a) != len(b):
        first = min(len(a), len(b)) + 1
    return dict(byte_identical=before == after, line_identical=a == b,
                generated_sha256=digest(generated), stored_sha256=digest(stored),
                stored_bytes=len(before), generated_bytes=len(after), first_differing_line=first,
                stored_line=a[first-1][:350] if first and first <= len(a) else None,
                generated_line=b[first-1][:350] if first and first <= len(b) else None)


def fresh_generation(compiler, qec_compiler, env):
    """Generate twice from authored programs; never replace a canonical artifact."""
    generator = compiler.with_name('prepare_qppm.exe')
    if not generator.is_file():
        return dict(status='UNAVAILABLE', reason='Build bin/prepare_qppm.exe beside the compiler')
    rows = []
    with tempfile.TemporaryDirectory(prefix='paper_candidates_') as temporary:
        folder = Path(temporary)
        for paper, name in PAPERS:
            source = ROOT / 'FormalRV/Audit' / paper / (name + '.prog')
            before = source_closure(source)
            row = dict(paper=paper, source_closure=[
                dict(path=p.relative_to(ROOT).as_posix(), sha256=h) for p, h in before.items()])
            generated = []
            for index in range(2):
                target = folder / f'{name}_{index}.qppm'
                result = subprocess.run([str(generator.resolve()), name, '-o', str(target)],
                                        cwd=ROOT, env=env, capture_output=True, text=True,
                                        encoding='utf-8', timeout=120)
                if result.returncode or not target.is_file():
                    row.update(status='REFUSED', diagnostics=(result.stdout+result.stderr)[-2000:])
                    break
                generated.append(target)
            else:
                row.update(status='PASS' if generated[0].read_bytes() == generated[1].read_bytes()
                           else 'NONDETERMINISTIC',
                           comparison_with_stored=compare_files(source.with_suffix('.qppm'), generated[0]),
                           generated_gadgets=len(re.findall(r'^gadget ', generated[0].read_text(encoding='utf-8'), re.M)))
                if paper == 'GidneyEkera2021':
                    stages = []
                    for index, qppm in enumerate(generated):
                        qec = folder / f'ge2021_{index}.qec'
                        result = subprocess.run([str(qec_compiler.resolve()), str(qppm), '--code',
                                                 'surface', '--distance', '27', '-o', str(qec)],
                                                cwd=ROOT, env=env, capture_output=True, text=True,
                                                encoding='utf-8', timeout=120)
                        if result.returncode or not qec.is_file():
                            row['fresh_qec'] = dict(status='REFUSED', diagnostics=(result.stdout+result.stderr)[-2000:])
                            break
                        stages.append(qec)
                    else:
                        row['fresh_qec'] = dict(status='PASS' if stages[0].read_bytes() == stages[1].read_bytes()
                                               else 'NONDETERMINISTIC', code=[729, 1, 27],
                                               sha256=digest(stages[0]), bytes=stages[0].stat().st_size,
                                               source_qppm_sha256=digest(generated[0]))
            if before != source_closure(source):
                row.update(status='SOURCE_CHANGED')
            rows.append(row)
    return dict(status='PASS' if all(r['status'] == 'PASS' and r.get('fresh_qec', {}).get('status', 'PASS') == 'PASS'
                                     for r in rows) else 'FAIL',
                compiler_sha256=digest(generator), papers=rows,
                scope='Repeatable candidate generation from current authored sources; stored artifacts are not reconciled; no semantic or resource certificate')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path,
                        default=ROOT / 'compiler/_build_resource_audit_fast/default/bin/main.exe')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--qec-compiler', type=Path)
    args = parser.parse_args()
    env = dict(os.environ)
    switch = Path('C:/Users/yezhu/AppData/Local/opam/4.14.1/bin')
    if switch.is_dir():
        env['PATH'] = str(switch) + os.pathsep + env['PATH']
    completed = subprocess.run([str(args.compiler.resolve()), 'progc', '--check',
                                *[name for _, name in PAPERS]], cwd=ROOT, env=env,
                               capture_output=True, text=True, encoding='utf-8', timeout=120)
    output = completed.stdout + completed.stderr
    observations = []
    for paper, name in PAPERS:
        match = re.search(r'^\s*' + re.escape(name) + r'\s+(OK|DIFFERS|REFUSED|NO ARTIFACT)\b',
                          output, re.M)
        folder = ROOT / 'FormalRV/Audit' / paper
        observations.append({'paper': paper, 'unit': name,
                             'status': match.group(1) if match else 'NO_VERDICT',
                             'source': (folder / (name + '.prog')).relative_to(ROOT).as_posix(),
                             'source_sha256': digest(folder / (name + '.prog')),
                             'qppm_sha256': digest(folder / (name + '.qppm'))})
    ok = completed.returncode == 0 and all(row['status'] == 'OK' for row in observations)
    result = {'status': 'PASS' if ok else 'FAIL', 'mode': 'read-only reproduction check',
              'generated_at': datetime.now(timezone.utc).isoformat(),
              'compiler': str(args.compiler.resolve()), 'compiler_sha256': digest(args.compiler),
              'compiler_exit_code': completed.returncode, 'papers': observations,
              'diagnostics': output[:2000], 'diagnostics_truncated': len(output) > 2000,
              'qppm_comparison': 'line equality (compiler normalizes CRLF); QEC uses byte equality',
              'interpretation': 'Reproduction is not compiler correctness. A differing artifact '
                                'must be reconciled before calling it current OCaml output.'}
    qec_compiler = args.qec_compiler or args.compiler.with_name('prepare_qec.exe')
    source = ROOT / 'FormalRV/Audit/GidneyEkera2021/GE2021.qppm'
    stored = ROOT / 'FormalRV/Audit/Resource/PaperInputs/GE2021/program.qec'
    with tempfile.TemporaryDirectory(prefix='audit_generation_') as temporary:
        generated = Path(temporary) / 'program.qec'
        prepared = subprocess.run([str(qec_compiler.resolve()), str(source), '--code',
                                   'surface', '--distance', '27', '-o', str(generated)],
                                  cwd=ROOT, env=env, capture_output=True, text=True,
                                  encoding='utf-8', timeout=120)
        qec_result = {'status': 'REFUSED', 'source': source.relative_to(ROOT).as_posix(),
                      'stored': stored.relative_to(ROOT).as_posix(),
                      'stored_sha256': digest(stored), 'distance': 27,
                      'compiler_sha256': digest(qec_compiler)}
        if prepared.returncode == 0 and generated.is_file():
            before, after = read_program_bytes(stored), generated.read_bytes()
            a, b = before.decode('utf-8-sig').splitlines(), after.decode('utf-8-sig').splitlines()
            first = next((i for i, (x, y) in enumerate(zip(a, b), 1) if x != y), None)
            if first is None and len(a) != len(b):
                first = min(len(a), len(b)) + 1
            qec_result.update(status='PASS' if before == after else 'DIFFERS',
                              regenerated_sha256=digest(generated), stored_bytes=len(before),
                              regenerated_bytes=len(after), first_differing_line=first,
                              stored_line=a[first-1][:350] if first and first <= len(a) else None,
                              regenerated_line=b[first-1][:350] if first and first <= len(b) else None,
                              layout_obligations_in_diagnostics=len(re.findall(
                                  r'^# layout .+$', prepared.stdout + prepared.stderr, re.M)))
        else:
            qec_result['diagnostics'] = prepared.stdout + prepared.stderr
    result['ge2021_qec_check'] = qec_result
    result['fresh_generation'] = fresh_generation(args.compiler, qec_compiler, env)
    ok = ok and qec_result['status'] == 'PASS' and result['fresh_generation']['status'] == 'PASS'
    result['status'] = 'PASS' if ok else 'FAIL'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    print(json.dumps({'status': result['status'], 'papers': [
        {'paper': row['paper'], 'status': row['status']} for row in observations],
        'ge2021_qec': qec_result['status'],
        'fresh_generation': result['fresh_generation']['status']}, indent=2))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
