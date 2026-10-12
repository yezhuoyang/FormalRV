"""Check the review layout and relocated Audit imports without rebuilding Lean."""
from __future__ import annotations

from pathlib import Path
import json
import re
import sys

from point_folder import (LISTING_REF, VERDICT, check_point, index_verdicts, machine_identity, point_machine,
                          read_json, rerun)
from program_sources import MACHINE_SUFFIX, folder_layout, iter_programs, read_program, stage_stem

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / 'FormalRV/Audit'
PAPERS = ('CainXu2026', 'Gidney2025', 'GidneyEkera2021', 'Vanilla')
PROGRAM_FORMATS = {'.prog', '.qppm', '.qec', '.sysprog'}
IMPORT = re.compile(r'^(?:(?:public|private)\s+)?import\s+(FormalRV\.[\w.]+)', re.M)


POINTS = {'with_a_verdict': 0, 'rerun': 0}     # counted by `check_points` for the report of `main`


def check_points(paper: Path, machine_stages: list[Path], vm_exe: str | None = None) -> list[str]:
    """The machine points of one paper (scripts/point_folder.py): every folder of `Resource/Sensitivity`
    and `Resource/Reports/PaperPoint`.  A verdict other than RESOURCE_VALIDATED passes only when the index
    `Resource/Sensitivity/README.md` records it (row `PaperPoint` for the paper point).  A stage folder in
    the machine layout at the paper root must be the paper point's listing.  Sensitivity points need a
    paper point, and no two points (the paper point included) have the same machine.  Without a VM run the
    check shows that the stored files agree with each other, not that a VM wrote the verdict; with `vm_exe`
    every point that passes is also run again (`point_folder.py verify --rerun`)."""
    errors = []

    def checked(folder: Path, verdict: str | None, is_paper: bool = False) -> list[str]:
        found = check_point(folder, ROOT, recorded=verdict, paper=is_paper)
        if (folder / VERDICT).is_file():
            POINTS['with_a_verdict'] += 1
            if vm_exe and not found:
                POINTS['rerun'] += 1
                found = rerun(folder, ROOT, is_paper, vm_exe, [])[0]
        return [f'Machine point {folder.relative_to(ROOT)}: {e}' for e in found]

    sensitivity = paper / 'Resource' / 'Sensitivity'
    paper_point = paper / 'Resource' / 'Reports' / 'PaperPoint'
    recorded = index_verdicts(sensitivity / 'README.md')
    points = []
    machines: list[tuple[str, object]] = []
    if sensitivity.is_dir():
        if not (sensitivity / 'README.md').is_file():
            errors.append(f'Missing index: {(sensitivity / "README.md").relative_to(ROOT)}')
        for entry in sorted(sensitivity.iterdir()):
            if entry.is_dir():
                points.append(entry.name)
                machine = point_machine(entry, ROOT)
                if machine is not None:
                    machines.append((entry.name, machine_identity(machine)))
                if entry.name not in recorded:
                    errors.append(f'Machine point without an index row: {entry.relative_to(ROOT)}')
                errors += checked(entry, recorded.get(entry.name))
            elif entry.name != 'README.md':
                errors.append(f'Unexpected file among the machine points: {entry.relative_to(ROOT)}')
    listed = None
    if points and not paper_point.is_dir():
        errors.append(f'Machine points without a paper point ({paper_point.relative_to(ROOT)}): '
                      f'{sensitivity.relative_to(ROOT)}')
    if paper_point.is_dir():
        points.append('PaperPoint')
        machine = point_machine(paper_point, ROOT, paper=True)
        if machine is not None:
            machines.insert(0, ('PaperPoint', machine_identity(machine)))
        errors += checked(paper_point, recorded.get('PaperPoint'), True)
        listed = read_json(paper_point / LISTING_REF, []).get('path')
    for at, (name, identity) in enumerate(machines):
        same = [other for other, seen in machines[:at] if seen == identity]
        if same:
            errors.append(f'Machine point {(sensitivity / name).relative_to(ROOT)}: the machine equals the '
                          f'machine of {same[0]}; the point changes nothing')
    for row in sorted(set(recorded) - set(points)):
        errors.append(f'Index row without a point folder: {sensitivity.relative_to(ROOT)}/{row}')
    for stage in machine_stages:
        if stage.relative_to(ROOT).as_posix() != listed:
            errors.append(f'Stage folder in the machine layout is not the listing of '
                          f'{paper_point.relative_to(ROOT)}: {stage.relative_to(ROOT)}')
    for branch in ('Resource', 'Semantic'):  # a machine-layout listing anywhere else is tied to no point
        for stage in iter_programs(paper / branch) if (paper / branch).is_dir() else ():
            if stage.is_dir() and folder_layout(stage) == 'machine' and stage.parent.parent != sensitivity:
                errors.append(f'Stage folder in the machine layout outside a machine point: {stage.relative_to(ROOT)}')
    return errors


def check(vm_exe: str | None = None) -> list[str]:
    errors = []
    for name in PAPERS:
        paper = AUDIT / name
        machine_stages = []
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
                elif [n for n in names if not n.endswith(path.suffix)] not in (
                        [], [stage_stem(path) + MACHINE_SUFFIX] if folder_layout(path) == 'machine' else []):
                    # the one member of another format: `NAME.machine`, first in `sources` (layout machine)
                    errors.append(f'Stage folder holds a file of another format: {path.relative_to(ROOT)}')
                elif folder_layout(path) == 'machine':
                    machine_stages.append(path)
            elif path.is_dir():
                if path.name not in {'Resource', 'Semantic'}:
                    errors.append(f'Unexpected paper-root directory: {path.relative_to(ROOT)}')
            elif path.suffix not in PROGRAM_FORMATS and path.name != 'README.md':
                # (the paper's guide `README.md` is the one other file a paper root holds)
                errors.append(f'Non-program file at paper root: {path.relative_to(ROOT)}')
        for branch in ('Resource', 'Semantic'):
            if not (paper / branch / 'README.md').is_file():
                errors.append(f'Missing index: {name}/{branch}/README.md')
        errors += check_points(paper, machine_stages, vm_exe)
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
        try:
            text = read_program(path).removeprefix('\ufeff')
        except SystemExit as e:  # a stage folder whose `sources` does not list exactly its files
            errors.append(f'Unreadable program stage: {path.relative_to(ROOT)}: {e}')
            continue
        if '#' in text:
            errors.append(f'Comment in program artifact: {path.relative_to(ROOT)}')
        for source in re.findall(r'^\s*use\s+([^\s]+)', text, re.M):
            if not (path.parent / source).exists():
                errors.append(f'Missing program include: {path.relative_to(ROOT)} -> {source}')
    return errors


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rerun', metavar='VM_EXE',
                        help='also run this VM again on every machine point and compare with the stored verdict')
    parser.add_argument('--root', help='check this tree instead of the repository of this script')
    options = parser.parse_args()
    if options.root:
        ROOT = Path(options.root).resolve()
        AUDIT = ROOT / 'FormalRV/Audit'
    problems = check(options.rerun)
    if options.rerun:
        verdicts = f'{POINTS["rerun"]} of {POINTS["with_a_verdict"]} stored VM verdicts were re-executed with {options.rerun}'
    else:
        verdicts = (f'{POINTS["with_a_verdict"]} stored VM verdicts were checked for consistency only and NOT '
                    're-executed; run with --rerun VM_EXE to re-execute them')
    print(json.dumps({'status': 'FAIL' if problems else 'PASS', 'paper_folders': len(PAPERS),
                      'machine_point_verdicts': verdicts, 'errors': problems}, indent=2))
    sys.exit(bool(problems))
