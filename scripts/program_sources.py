"""Program stages as source folders: split a .prog/.qppm/.qec/.sysprog into a folder, and join it back.

A stage `NAME.<ext>` is a folder (user decision 2026-10-01) holding:
  `NAME.<ext>`             the header: the shared declarations (params, defines, codes, machine, ...), with the
                           `spec` blocks that stand among them (a .sysprog's gadget prototypes);
  `<gadget>.<ext>`         one gadget's implementation (with its `exit` block);
  `<gadget>.spec.<ext>`    that gadget's specification;
  `main.<ext>`             the main program (with the declarations written after it, e.g. its `resource`);
  `main.spec.<ext>`        the main program's specification;
  `sources`                the build list: the files in the order they are joined.
A gadget whose name is the header's, `main` or `sources` gets the file `<gadget>.gadget.<ext>`.

Building a stage joins the listed files in order, like compiling a list of sources against one header.  The
join reproduces the original file byte for byte; `split` checks that before it writes, and blocks are never
reordered (a file whose groups are not contiguous is refused).

usage: python scripts/program_sources.py split STAGE_FILE OUT_DIR
       python scripts/program_sources.py join STAGE_DIR [OUT_FILE]       (stdout without OUT_FILE)
       python scripts/program_sources.py check STAGE_DIR ORIGINAL_FILE
       python scripts/program_sources.py survey FILE...                  (dry run: the plan, nothing written)
       python scripts/program_sources.py convert ROOT SNAPSHOT [--exclude TEXT]... [--apply]
       python scripts/program_sources.py restore SNAPSHOT ROOT

Library (every reader of program text uses these; a single-file stage reads exactly as before):
  `read_program(path) -> str`          a stage's text, from a folder or a single file;
  `read_program_bytes(path) -> bytes`  the same as UTF-8 bytes (a single file's bytes unchanged);
  `is_stage_folder(path)`              a folder named `*.<ext>` holding a `sources` list;
  `write_program(path, text)`          write a stage keeping its form (a folder is re-split and swapped in);
  `iter_programs(root, pattern)`       like `root.rglob(pattern)` over stages: yields a stage folder as one
                                       program and never its member files.
Other code imports it as `from scripts.program_sources import ...` with the repository root on `sys.path`.
"""
from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

STAGE_EXTENSIONS = ('.prog', '.qppm', '.qec', '.sysprog')


def is_stage_folder(path) -> bool:
    p = Path(path)
    return p.suffix in STAGE_EXTENSIONS and p.is_dir()


def read_program(path) -> str:
    """The text of a program stage: a folder's listed sources joined, or a single file's text."""
    p = Path(path)
    if is_stage_folder(p):
        return join(p)
    return p.read_text(encoding='utf-8', newline='')


def read_program_bytes(path) -> bytes:
    """The bytes of a program stage: a folder's joined text as UTF-8, or a single file's bytes."""
    p = Path(path)
    if is_stage_folder(p):
        return join(p).encode('utf-8')
    return p.read_bytes()


def write_program(path, text: str, newline: str | None = None) -> None:
    """Write a program stage, keeping the target's form: a stage folder is re-split (built complete beside it,
    checked, then swapped in); anything else is written as a single file.  `newline` means what it means for
    `Path.write_text` (None: '\n' becomes os.linesep; '' or '\n': written as is), so a `write_text` call can
    be replaced by this one without changing the bytes written."""
    import os
    if newline is None:
        newline = os.linesep
    if newline not in ('', '\n'):
        text = text.replace('\n', newline)
    p = Path(path)
    if not is_stage_folder(p):
        p.write_bytes(text.encode('utf-8'))
        return
    runs = plan(text, stage_stem(p))
    staged = p.parent / f'.{p.name}.writing'
    old = p.parent / f'.{p.name}.old'
    for leftover in (staged, old):
        if leftover.exists():
            raise SystemExit(f'{leftover} exists: an earlier write was interrupted; inspect it')
    staged.mkdir()
    for name, body in runs:
        (staged / f'{name}{p.suffix}').write_bytes(body.encode('utf-8'))
    (staged / 'sources').write_bytes(''.join(f'{name}{p.suffix}\n' for name, _ in runs).encode('utf-8'))
    if join(staged) != text:
        raise SystemExit(f'{p}: the written folder does not join back')
    p.rename(old)
    staged.rename(p)
    for member in old.iterdir():
        member.unlink()
    old.rmdir()


def iter_programs(root, pattern: str = '*'):
    """`root.rglob(pattern)` for program stages, in sorted order: a stage folder is one program (its member
    files are not listed), and directories that are not stages are searched."""
    import fnmatch
    root = Path(root)
    found = []
    stack = [root]
    while stack:
        directory = stack.pop()
        for child in directory.iterdir():
            if child.is_dir():
                if is_stage_folder(child):
                    if fnmatch.fnmatch(child.name, pattern):
                        found.append(child)
                else:
                    stack.append(child)
            elif child.suffix in STAGE_EXTENSIONS and fnmatch.fnmatch(child.name, pattern):
                found.append(child)
    return sorted(found)


def blocks(text: str) -> list[str]:
    """Top-level blocks: a line in column 0 and every following line that is indented or empty."""
    parts: list[list[str]] = []
    pieces = text.split('\n')
    lines = [l + '\n' for l in pieces[:-1]] + ([pieces[-1]] if pieces[-1] else [])
    for line in lines:
        starts = line[:1] not in ('', ' ', '\t', '\n', '\r')
        if starts or not parts:
            parts.append([line])
        else:
            parts[-1].append(line)
    return [''.join(p) for p in parts]


HEADS = (('gadget', re.compile(r'gadget\s+([^\s\[(:]+)')),
         ('exit', re.compile(r'exit\s+([^\s:]+)\s*:')),
         ('spec', re.compile(r'spec\s+([^\s:]+)\s*:')))
PROGRAM = re.compile(r"program\b\s*([A-Za-z_][\w']*)?")
UNSAFE = re.compile(r'[\\/:*?"<>|]')


def head_kind(block: str) -> tuple[str, str | None]:
    head = block.split('\n', 1)[0]
    for kind, pattern in HEADS:
        m = pattern.match(head)
        if m:
            return kind, m.group(1)
    m = PROGRAM.match(head)
    if m:
        return 'program', m.group(1)
    return 'decl', None


def plan(text: str, stem: str) -> list[tuple[str, str]]:
    """(file name without extension, contents) in build order; refuses rather than reorder."""
    bs = blocks(text)
    kinds = [head_kind(b) for b in bs]
    programs = {name for k, name in kinds if k == 'program' and name} | {'program'}
    gadgets = {name for k, name in kinds if k == 'gadget'}
    last_gadget = max((i for i, (k, _) in enumerate(kinds) if k in ('gadget', 'exit')), default=-1)
    first_program = min((i for i, (k, _) in enumerate(kinds) if k == 'program'), default=len(kinds))
    owner: list[str] = []
    for i, (k, name) in enumerate(kinds):
        if k in ('gadget', 'exit'):
            owner.append('G:' + name)
        elif k == 'program':
            owner.append('MAIN')
        elif k == 'spec':
            owner.append('S:' + ('main' if name in programs and name not in gadgets else name))
        elif i > last_gadget and (last_gadget >= 0 or i > first_program):
            # declarations after every gadget are the main program's: its `params`/`witness`, its `resource`
            # summary, or (in a listing without a `program` header) its top-level instructions
            owner.append('MAIN')
        else:
            owner.append('HEADER')
    heads = [i for i, o in enumerate(owner) if o == 'HEADER']
    if heads:
        for i in range(heads[0], heads[-1]):
            if owner[i].startswith('S:'):
                owner[i] = 'HEADER'  # specs among the declarations are the header's prototypes
    names: list[str] = []
    for o in owner:
        if o == 'HEADER':
            names.append(stem)
        elif o == 'MAIN':
            names.append('main')
        elif o.startswith('G:'):
            g = UNSAFE.sub('_', o[2:])
            names.append(g + '.gadget' if g in (stem, 'main', 'sources') else g)
        else:
            names.append(UNSAFE.sub('_', o[2:]) + '.spec')
    runs: list[tuple[str, list[str]]] = []
    for name, b in zip(names, bs):
        if runs and runs[-1][0] == name:
            runs[-1][1].append(b)
        else:
            runs.append((name, [b]))
    order = [n for n, _ in runs]
    dup = sorted({n for n in order if order.count(n) > 1})
    if dup:
        raise ValueError(f'groups not contiguous: {", ".join(dup[:5])}')
    if len({n.lower() for n in order}) != len(order):
        raise ValueError('two files differ only in letter case')
    out = [(n, ''.join(b)) for n, b in runs]
    if ''.join(c for _, c in out) != text:
        raise ValueError('the split does not reproduce the file')
    return out


def stage_stem(path: Path) -> str:
    """`CainXu2026.prog` -> `CainXu2026`; `GE2021.shared.prog` -> `GE2021.shared`."""
    return path.name[: -len(path.suffix)]


def split(src: Path, out: Path) -> None:
    ext = out.suffix  # the folder's name is the stage's: it names the header and the members' extension
    if ext not in STAGE_EXTENSIONS:
        raise SystemExit(f'{out}: a stage folder is named NAME{"|".join(STAGE_EXTENSIONS)}')
    text = src.read_text(encoding='utf-8', newline='')
    runs = plan(text, stage_stem(out))
    if out.exists() and any(out.iterdir()):
        raise SystemExit(f'{out} exists and is not empty')
    out.mkdir(parents=True, exist_ok=True)
    for name, body in runs:
        (out / f'{name}{ext}').write_text(body, encoding='utf-8', newline='')
    (out / 'sources').write_text(''.join(f'{name}{ext}\n' for name, _ in runs), encoding='utf-8', newline='')
    check(out, src)
    print(f'{src} -> {out}: {len(runs)} files')


def join(stage: Path) -> str:
    names = [l.strip() for l in (stage / 'sources').read_text(encoding='utf-8').splitlines() if l.strip()]
    present = {p.name for p in stage.iterdir() if p.name != 'sources'}
    missing = [n for n in names if n not in present]
    unlisted = sorted(present - set(names))
    if missing or unlisted:
        raise SystemExit(f'{stage}: missing {missing}, not in sources {unlisted}')
    return ''.join((stage / n).read_text(encoding='utf-8', newline='') for n in names)


def check(stage: Path, original: Path) -> None:
    a = join(stage).encode('utf-8')
    b = original.read_bytes()
    if a != b:
        raise SystemExit(f'{stage}: join differs from {original}')
    print(f'{stage}: join == {original.name} (md5 {hashlib.md5(a).hexdigest()})')


def convert(root: Path, snapshot: Path, exclude: list[str], apply: bool) -> None:
    """Turn every single-file stage under ROOT into a folder at the same path.

    Check mode (the default) plans every file and writes nothing.  With --apply each file is split into a
    staging folder beside it (named so no walker takes it for a stage), the join is compared with the file's
    bytes, the file is moved into SNAPSHOT (same relative path) and the folder renamed into its place.
    `restore SNAPSHOT ROOT` inverts it.  A path containing any EXCLUDE substring is left alone."""
    files = [p for p in sorted(root.rglob('*'))
             if p.suffix in STAGE_EXTENSIONS and p.is_file() and not is_stage_folder(p.parent)]
    done = skipped = refused = 0
    for src in files:
        rel = src.relative_to(root)
        if any(x in rel.as_posix() for x in exclude):
            skipped += 1
            continue
        raw = src.read_bytes()
        try:
            text = raw.decode('utf-8')
            runs = plan(text, stage_stem(src))
        except (ValueError, UnicodeDecodeError) as e:
            refused += 1
            print(f'REFUSED {rel}: {e}')
            continue
        if not apply:
            done += 1
            continue
        staged = src.parent / f'.{src.name}.splitting'
        if staged.exists():
            raise SystemExit(f'{staged} exists: a previous run was interrupted; inspect it')
        staged.mkdir()
        for name, body in runs:
            (staged / f'{name}{src.suffix}').write_bytes(body.encode('utf-8'))
        (staged / 'sources').write_bytes(''.join(f'{name}{src.suffix}\n' for name, _ in runs).encode('utf-8'))
        if join(staged).encode('utf-8') != raw:
            raise SystemExit(f'{rel}: the staged folder does not join back')
        kept = snapshot / rel
        kept.parent.mkdir(parents=True, exist_ok=True)
        if kept.exists():
            raise SystemExit(f'{kept} exists in the snapshot')
        src.replace(kept)
        staged.rename(src)
        done += 1
    print(f'{"converted" if apply else "would convert"} {done}, excluded {skipped}, refused {refused}')


def restore(snapshot: Path, root: Path) -> None:
    """Invert `convert --apply`: put each snapshotted file back in place of its folder (the folder's join must
    still equal the file, so nothing edited since the conversion is lost)."""
    for kept in sorted(p for p in snapshot.rglob('*') if p.is_file()):
        target = root / kept.relative_to(snapshot)
        if is_stage_folder(target):
            if join(target).encode('utf-8') != kept.read_bytes():
                print(f'KEPT FOLDER {target}: edited since the conversion')
                continue
            for member in target.iterdir():
                member.unlink()
            target.rmdir()
        if not target.exists():
            kept.replace(target)


def survey(paths: list[str]) -> None:
    bad = 0
    for p in map(Path, paths):
        try:
            runs = plan(p.read_text(encoding='utf-8', newline=''), stage_stem(p))
            print(f'OK {p}: {len(runs)} files')
        except (ValueError, UnicodeDecodeError) as e:
            bad += 1
            print(f'REFUSED {p}: {e}')
    print(f'{len(paths) - bad} ok, {bad} refused')


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'split' and len(sys.argv) == 4:
        try:
            split(Path(sys.argv[2]), Path(sys.argv[3]))
        except ValueError as e:
            raise SystemExit(f'{sys.argv[2]}: {e}')
    elif cmd == 'join' and len(sys.argv) in (3, 4):
        text = join(Path(sys.argv[2]))
        if len(sys.argv) == 4:
            Path(sys.argv[3]).write_text(text, encoding='utf-8', newline='')
        else:
            sys.stdout.write(text)
    elif cmd == 'check' and len(sys.argv) == 4:
        check(Path(sys.argv[2]), Path(sys.argv[3]))
    elif cmd == 'survey' and len(sys.argv) >= 3:
        survey(sys.argv[2:])
    elif cmd == 'convert' and len(sys.argv) >= 4:
        rest = sys.argv[4:]
        convert(Path(sys.argv[2]), Path(sys.argv[3]),
                [rest[i + 1] for i, a in enumerate(rest) if a == '--exclude'], '--apply' in rest)
    elif cmd == 'restore' and len(sys.argv) == 4:
        restore(Path(sys.argv[2]), Path(sys.argv[3]))
    else:
        raise SystemExit(__doc__)
