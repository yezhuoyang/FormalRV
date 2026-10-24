"""Check the review layout and relocated Audit imports without rebuilding Lean."""
from __future__ import annotations

from pathlib import Path
import json
import os
import re
import subprocess
import sys

from program_sources import MACHINE_SUFFIX, folder_layout, iter_programs, read_program, stage_stem

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / 'FormalRV/Audit'
PAPERS = ('CainXu2026', 'Gidney2025', 'GidneyEkera2021', 'Textbook')
PROGRAM_FORMATS = {'.prog', '.qppm', '.qec', '.sysprog'}
IMPORT = re.compile(r'^(?:(?:public|private)\s+)?import\s+(FormalRV\.[\w.]+)', re.M)

# The machine points are judged by the OCaml tool point_folder (ftq_vm/ocaml/points): the executable the
# variable FORMALRV_POINT_FOLDER names, else the one `dune build --root ftq_vm/ocaml ./points/point_folder.exe`
# leaves in the repository of this script.  It is asked for only when a paper has machine points or their index.
POINT_TOOL_VARIABLE = 'FORMALRV_POINT_FOLDER'
POINT_TOOL_BUILT = Path(__file__).resolve().parents[1] / 'ftq_vm/ocaml/_build/default/points/point_folder.exe'


POINTS = {'with_a_verdict': 0, 'rerun': 0}     # counted by `check_points` for the report of `main`


def point_tool(*arguments) -> dict:
    """What `point_folder ARGUMENTS` prints: one JSON object (its commands `facts` and `index`)."""
    named = os.environ.get(POINT_TOOL_VARIABLE)
    tool = Path(named) if named else POINT_TOOL_BUILT
    if not tool.is_file():
        raise SystemExit(f'{tool}: the point-folder tool that checks the machine points is not built; run '
                         f'`dune build --root ftq_vm/ocaml ./points/point_folder.exe`, or name the executable in '
                         f'{POINT_TOOL_VARIABLE}')
    run = subprocess.run([str(tool), *map(str, arguments)], capture_output=True)
    try:
        answer = json.loads(run.stdout.decode('utf-8'))
    except ValueError:
        answer = None
    if run.returncode != 0 or not isinstance(answer, dict):
        raise SystemExit(f'{tool} {arguments[0]}: exit {run.returncode}, no JSON object: '
                         f'{(run.stdout + run.stderr).decode("utf-8", "replace")[:600]}')
    return answer


def check_points(paper: Path, machine_stages: list[Path], vm_exe: str | None = None) -> list[str]:
    """The machine points of one paper (the tool point_folder, ftq_vm/ocaml/points): every folder of
    `Resource/Sensitivity` and `Resource/Reports/PaperPoint`.  A verdict other than RESOURCE_VALIDATED passes only
    when the index `Resource/Sensitivity/README.md` records it (row `PaperPoint` for the paper point).  A stage
    folder in the machine layout at the paper root must be the paper point's listing.  Sensitivity points need a
    paper point, and no two points (the paper point included) have the same machine.  Without a VM run the
    check shows that the stored files agree with each other, not that a VM wrote the verdict; with `vm_exe`
    every point that passes is also run again (`point_folder facts --rerun`)."""
    errors = []

    def facts(folder: Path, verdict: str | None, is_paper: bool = False) -> dict:
        """The tool's facts of one point: its defects (`errors`), its machine's identity, its listing."""
        # (`--option=VALUE`: on Windows the tool's runtime expands `*` and `?` in a word that names a file)
        found = point_tool('facts', folder, f'--root={ROOT}', *(['--paper'] if is_paper else []),
                           *([f'--recorded={verdict}'] if verdict is not None else []),
                           *([f'--rerun={vm_exe}'] if vm_exe else []))
        POINTS['with_a_verdict'] += found['verdict_stored']
        POINTS['rerun'] += found['rerun']
        found['errors'] = [f'Machine point {folder.relative_to(ROOT)}: {e}' for e in found['errors']]
        return found

    sensitivity = paper / 'Resource' / 'Sensitivity'
    paper_point = paper / 'Resource' / 'Reports' / 'PaperPoint'
    recorded = point_tool('index', sensitivity / 'README.md') if (sensitivity / 'README.md').is_file() else {}
    points = []
    machines: list[tuple[str, str]] = []
    if sensitivity.is_dir():
        if not (sensitivity / 'README.md').is_file():
            errors.append(f'Missing index: {(sensitivity / "README.md").relative_to(ROOT)}')
        for entry in sorted(sensitivity.iterdir()):
            if entry.is_dir():
                points.append(entry.name)
                found = facts(entry, recorded.get(entry.name))
                if found['machine_identity'] is not None:
                    machines.append((entry.name, found['machine_identity']))
                if entry.name not in recorded:
                    errors.append(f'Machine point without an index row: {entry.relative_to(ROOT)}')
                errors += found['errors']
            elif entry.name != 'README.md':
                errors.append(f'Unexpected file among the machine points: {entry.relative_to(ROOT)}')
    listed = None
    if points and not paper_point.is_dir():
        errors.append(f'Machine points without a paper point ({paper_point.relative_to(ROOT)}): '
                      f'{sensitivity.relative_to(ROOT)}')
    if paper_point.is_dir():
        points.append('PaperPoint')
        found = facts(paper_point, recorded.get('PaperPoint'), True)
        if found['machine_identity'] is not None:
            machines.insert(0, ('PaperPoint', found['machine_identity']))
        errors += found['errors']
        listed = found['listing']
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
            # as Progc.expand_uses and SourceLoad.expandUses resolve it: beside the file, then from the root
            if not ((path.parent / source).exists() or (ROOT / source).exists()):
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
