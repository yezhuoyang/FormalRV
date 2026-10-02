"""Check the review layout and relocated Audit imports without rebuilding Lean."""
from __future__ import annotations

from pathlib import Path
import json
import re
import sys

from program_sources import iter_programs, read_program

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / 'FormalRV/Audit'
PAPERS = ('CainXu2026', 'Gidney2025', 'GidneyEkera2021', 'Babbush2026',
          'Peng2022', 'Pinnacle', 'Xu2024', 'Vanilla')
PROGRAM_FORMATS = {'.prog', '.qppm', '.qec', '.sysprog'}
IMPORT = re.compile(r'^(?:(?:public|private)\s+)?import\s+(FormalRV\.[\w.]+)', re.M)


def check() -> list[str]:
    errors = []
    for name in PAPERS:
        paper = AUDIT / name
        for path in paper.iterdir():
            if path.is_dir() and path.suffix in PROGRAM_FORMATS:
                # A stage folder (scripts/program_sources.py): a header, one file per gadget, the main program,
                # and `sources`, the build list that joins them.
                listed = path / 'sources'
                names = [l.strip() for l in listed.read_text(encoding='utf-8').splitlines() if l.strip()] \
                    if listed.is_file() else None
                present = {p.name for p in path.iterdir()} - {'sources'}
                if names is None:
                    errors.append(f'Stage folder without a `sources` build list: {path.relative_to(ROOT)}')
                elif set(names) != present or len(names) != len(set(names)):
                    errors.append(f'Stage folder `sources` does not list exactly its files: {path.relative_to(ROOT)}')
                elif any(not n.endswith(path.suffix) for n in names):
                    errors.append(f'Stage folder holds a file of another format: {path.relative_to(ROOT)}')
            elif path.is_dir():
                if path.name not in {'Resource', 'Semantic'}:
                    errors.append(f'Unexpected paper-root directory: {path.relative_to(ROOT)}')
            elif path.suffix not in PROGRAM_FORMATS:
                errors.append(f'Non-program file at paper root: {path.relative_to(ROOT)}')
        for branch in ('Resource', 'Semantic'):
            if not (paper / branch / 'README.md').is_file():
                errors.append(f'Missing index: {name}/{branch}/README.md')
        for path in paper.rglob('*.lean'):
            rel = path.relative_to(paper)
            if (len(rel.parts) < 3 and path.name != 'Overview.lean') or rel.parts[0] not in {'Resource', 'Semantic'}:
                errors.append(f'Uncategorized proof: {path.relative_to(ROOT)}')

    modules = {}
    for path in (ROOT / 'FormalRV').rglob('*.lean'):
        module = path.relative_to(ROOT).with_suffix('').as_posix().replace('/', '.')
        modules[module] = path
    for module, path in modules.items():
        text = path.read_text(encoding='utf-8-sig')
        for target in IMPORT.findall(text):
            if target.startswith('FormalRV.Audit.') and target not in modules:
                errors.append(f'Missing Audit import: {module} -> {target}')
        # Lean source macros bind paths from the repository root.
        if module.startswith('FormalRV.Audit.'):
            for target in re.findall(r'\bfrom\s+"(FormalRV/[^"\n]+\.(?:prog|qppm|qec|sysprog))"', text):
                if not (ROOT / target).exists():  # a file or a stage folder
                    errors.append(f'Missing bound program: {module} -> {target}')

    for path in iter_programs(AUDIT):  # a stage folder is one program; its member files are not
        text = read_program(path).removeprefix('\ufeff')
        if '#' in text:
            errors.append(f'Comment in program artifact: {path.relative_to(ROOT)}')
        for source in re.findall(r'^\s*use\s+([^\s]+)', text, re.M):
            if not (path.parent / source).exists():
                errors.append(f'Missing program include: {path.relative_to(ROOT)} -> {source}')
    return errors


if __name__ == '__main__':
    problems = check()
    print(json.dumps({'status': 'FAIL' if problems else 'PASS',
                      'paper_folders': len(PAPERS), 'errors': problems}, indent=2))
    sys.exit(bool(problems))
