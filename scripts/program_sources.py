"""Program stages as source folders: split a .prog/.qppm/.qec/.sysprog into a folder, and join it back.

A stage `NAME.<ext>` is a folder (user decision 2026-10-01) holding:
  `NAME.<ext>`             the header: the shared declarations (params, defines, codes, machine, ...), with the
                           `spec` blocks that stand among them (a .sysprog's gadget prototypes);
  `<gadget>.<ext>`         one gadget's implementation (with its `exit` block);
  `<gadget>.spec.<ext>`    that gadget's specification;
  `main.<ext>`             the main program (with the declarations written after it, e.g. its `resource`);
  `main.spec.<ext>`        the main program's specification;
  `sources`                the build list: the files in the order they are joined.
A gadget whose name is the header's, `main` or `sources` gets the file `<gadget>.gadget.<ext>`; a name over 64
characters gets its first 40, `__` and 12 hex digits of its MD5 (`member_base`).

Layout `machine` (opt-in per folder; `docs/design/PROGRAM_STAGE_FOLDERS.md`): the text starts with its
`machine` block, and that block with the `spec` blocks directly after it is the first member, `NAME.machine`
(the machine input the stage was compiled for).  Every other block follows the rule above.  A folder whose
`sources` starts with `NAME.machine` has this layout and keeps it when rewritten.

Building a stage joins the listed files in order, like compiling a list of sources against one header.  The
join reproduces the original file byte for byte; `split` checks that before it writes, and blocks are never
reordered (a file whose groups are not contiguous is refused).

usage: python scripts/program_sources.py split [--layout machine] STAGE_FILE OUT_DIR
       python scripts/program_sources.py join STAGE_DIR [OUT_FILE]       (stdout without OUT_FILE)
       python scripts/program_sources.py check STAGE_DIR ORIGINAL_FILE
       python scripts/program_sources.py survey [--layout machine] FILE...   (dry run: the plan, nothing written)
       python scripts/program_sources.py convert ROOT SNAPSHOT [--exclude TEXT]... [--apply]
       python scripts/program_sources.py restore SNAPSHOT ROOT

Library (every reader of program text uses these; a single-file stage reads exactly as before):
  `read_program(path) -> str`          a stage's text, from a folder or a single file;
  `read_program_bytes(path) -> bytes`  the same as UTF-8 bytes (a single file's bytes unchanged);
  `is_stage_folder(path)`              a folder named `*.<ext>` holding a `sources` list;
  `write_program(path, text)`          write a stage keeping its form and layout (a folder is re-split and
                                       swapped in);
  `folder_layout(path)`                the layout of a stage folder: None, or 'machine';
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


def read_exact(path) -> str:
    """A file's text exactly as stored (UTF-8, no newline translation).  The same as
    `Path.read_text(encoding='utf-8', newline='')`, whose `newline` argument needs Python
    3.13; this form also runs on the 3.12 that CI uses."""
    with open(path, encoding='utf-8', newline='') as f:
        return f.read()


def read_program(path) -> str:
    """The text of a program stage: a folder's listed sources joined, or a single file's text."""
    p = Path(path)
    if is_stage_folder(p):
        return join(p)
    return read_exact(p)


def read_program_bytes(path) -> bytes:
    """The bytes of a program stage: a folder's joined text as UTF-8, or a single file's bytes."""
    p = Path(path)
    if is_stage_folder(p):
        return join(p).encode('utf-8')
    return p.read_bytes()


def folder_layout(path) -> str | None:
    """The layout of a stage folder: 'machine' when its build list starts with `NAME.machine`, else None."""
    p = Path(path)
    listed = p / 'sources'
    if not listed.is_file():
        return None
    names = [l.strip() for l in listed.read_text(encoding='utf-8').splitlines() if l.strip()]
    return 'machine' if names and names[0] == stage_stem(p) + MACHINE_SUFFIX else None


def write_program(path, text: str, newline: str | None = None, layout: str | None = None) -> None:
    """Write a program stage, keeping the target's form: a stage folder is re-split (built complete beside it,
    checked, then swapped in); anything else is written as a single file.  `newline` means what it means for
    `Path.write_text` (None: '\n' becomes os.linesep; '' or '\n': written as is), so a `write_text` call can
    be replaced by this one without changing the bytes written.  A folder keeps its layout; `layout` asks
    for one (see `plan`)."""
    import os
    if newline is None:
        newline = os.linesep
    if newline not in ('', '\n'):
        text = text.replace('\n', newline)
    p = Path(path)
    if not is_stage_folder(p):
        p.write_bytes(text.encode('utf-8'))
        return
    runs = plan(text, stage_stem(p), p.suffix, layout or folder_layout(p))
    staged = p.parent / f'.{p.name}.writing'
    old = p.parent / f'.{p.name}.old'
    for leftover in (staged, old):
        if leftover.exists():
            raise SystemExit(f'{leftover} exists: an earlier write was interrupted; inspect it')
    staged.mkdir()
    for name, body in runs:
        (staged / name).write_bytes(body.encode('utf-8'))
    (staged / 'sources').write_bytes(''.join(f'{name}\n' for name, _ in runs).encode('utf-8'))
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


def member_base(name: str) -> str:
    """A member's base name: a name over 64 characters (a gadget cloned by value names its arguments) is cut
    to its first 40 and the first 12 hex digits of its MD5, so that paths stay within the platform's limit;
    the member's text still names the gadget in full. compiler/lib/syntax/program_source.ml applies the same
    rule."""
    s = UNSAFE.sub('_', name)
    return s if len(s) <= 64 else s[:40] + '__' + hashlib.md5(s.encode('utf-8')).hexdigest()[:12]
MACHINE = re.compile(r'machine[ \t\n\r\x0b\x0c{]')
MACHINE_SUFFIX = '.machine'
LAYOUTS = (None, 'machine')
# A writer may drop comments (the OCaml one does); the machine member must stay byte-equal to the machine
# input, so a text with a `#` is refused in this layout by every writer, with this message.
COMMENT_IN_MACHINE_LAYOUT = 'layout machine: the text holds a `#`; a stage in this layout has no comments'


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


def machine_blocks(bs: list[str], kinds: list[tuple[str, str | None]], programs: set, gadgets: set) -> int:
    """Layout `machine`: how many leading blocks form the member `NAME.machine`, namely the machine block
    and the `spec` blocks directly after it.  Refuses a text that does not start with a complete machine
    block, and a spec there that names a gadget or the program (that spec belongs beside its gadget)."""
    if not bs or not MACHINE.match(bs[0]):
        raise ValueError('layout machine: the text does not start with a machine block')
    if bs[0].count('{') != bs[0].count('}'):
        raise ValueError('layout machine: the machine block does not close in its own block')
    n = 1
    while n < len(bs) and kinds[n][0] == 'spec':
        if kinds[n][1] in programs or kinds[n][1] in gadgets:
            raise ValueError(f'layout machine: spec {kinds[n][1]} directly after the machine block names a '
                             'gadget or the program')
        n += 1
    return n


def plan(text: str, stem: str, ext: str = '', layout: str | None = None) -> list[tuple[str, str]]:
    """(file name, contents) in build order; refuses rather than reorder.  A file name is the member's base
    name followed by `ext` (the stage's extension; without it, the base names).  `layout` None is the plain
    rule; 'machine' also makes the leading machine block and the specs directly after it the member
    `<stem>.machine` (`machine_blocks`), and needs `ext`."""
    if layout not in LAYOUTS:
        raise ValueError(f'unknown layout {layout!r}')
    if layout == 'machine' and not ext:
        raise ValueError('layout machine: the stage extension is needed to name the members')
    if layout == 'machine' and '#' in text:
        raise ValueError(COMMENT_IN_MACHINE_LAYOUT)
    bs = blocks(text)
    kinds = [head_kind(b) for b in bs]
    programs = {name for k, name in kinds if k == 'program' and name} | {'program'}
    gadgets = {name for k, name in kinds if k == 'gadget'}
    n_machine = machine_blocks(bs, kinds, programs, gadgets) if layout == 'machine' else 0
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
    for i in range(n_machine):
        owner[i] = 'MACHINE'
    heads = [i for i, o in enumerate(owner) if o == 'HEADER']
    if heads:
        for i in range(heads[0], heads[-1]):
            if owner[i].startswith('S:'):
                owner[i] = 'HEADER'  # specs among the declarations are the header's prototypes
    names: list[str] = []
    for o in owner:
        if o == 'HEADER':
            names.append(stem + ext)
        elif o == 'MACHINE':
            names.append(stem + MACHINE_SUFFIX)
        elif o == 'MAIN':
            names.append('main' + ext)
        elif o.startswith('G:'):
            g = member_base(o[2:])
            names.append((g + '.gadget' if g in (stem, 'main', 'sources') else g) + ext)
        else:
            names.append(member_base(o[2:]) + '.spec' + ext)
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


def split(src: Path, out: Path, layout: str | None = None) -> None:
    ext = out.suffix  # the folder's name is the stage's: it names the header and the members' extension
    if ext not in STAGE_EXTENSIONS:
        raise SystemExit(f'{out}: a stage folder is named NAME{"|".join(STAGE_EXTENSIONS)}')
    text = read_exact(src)
    runs = plan(text, stage_stem(out), ext, layout)
    if out.exists() and any(out.iterdir()):
        raise SystemExit(f'{out} exists and is not empty')
    out.mkdir(parents=True, exist_ok=True)
    for name, body in runs:
        (out / name).write_text(body, encoding='utf-8', newline='')
    (out / 'sources').write_text(''.join(f'{name}\n' for name, _ in runs), encoding='utf-8', newline='')
    check(out, src)
    print(f'{src} -> {out}: {len(runs)} files')


def join(stage: Path) -> str:
    names = [l.strip() for l in (stage / 'sources').read_text(encoding='utf-8').splitlines() if l.strip()]
    present = {p.name for p in stage.iterdir() if p.name != 'sources'}
    missing = [n for n in names if n not in present]
    unlisted = sorted(present - set(names))
    if missing or unlisted:
        raise SystemExit(f'{stage}: missing {missing}, not in sources {unlisted}')
    return ''.join(read_exact(stage / n) for n in names)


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
            runs = plan(text, stage_stem(src), src.suffix)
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
            (staged / name).write_bytes(body.encode('utf-8'))
        (staged / 'sources').write_bytes(''.join(f'{name}\n' for name, _ in runs).encode('utf-8'))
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


def survey(paths: list[str], layout: str | None = None) -> None:
    bad = 0
    for p in map(Path, paths):
        try:
            runs = plan(read_exact(p), stage_stem(p), p.suffix, layout)
            print(f'OK {p}: {len(runs)} files')
        except (ValueError, UnicodeDecodeError) as e:
            bad += 1
            print(f'REFUSED {p}: {e}')
    print(f'{len(paths) - bad} ok, {bad} refused')


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    layout = None
    if cmd in ('split', 'survey') and len(sys.argv) > 3 and sys.argv[2] == '--layout':
        layout = sys.argv[3]
        del sys.argv[2:4]
    if cmd == 'split' and len(sys.argv) == 4:
        try:
            split(Path(sys.argv[2]), Path(sys.argv[3]), layout)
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
        survey(sys.argv[2:], layout)
    elif cmd == 'convert' and len(sys.argv) >= 4:
        rest = sys.argv[4:]
        convert(Path(sys.argv[2]), Path(sys.argv[3]),
                [rest[i + 1] for i, a in enumerate(rest) if a == '--exclude'], '--apply' in rest)
    elif cmd == 'restore' and len(sys.argv) == 4:
        restore(Path(sys.argv[2]), Path(sys.argv[3]))
    else:
        raise SystemExit(__doc__)
