"""Remove number prefixes from program file names (user decision 2026-10-01: "I don't want to see useless prefix
anywhere"), and rewrite every reference to the old names.

Renames, in this order:
  1. collisions (user decisions 2026-10-01): an older `<Name>.prog`/`<Name>.spec` pair beside a numbered pipeline
     `NN_<Name>.*` becomes `<Name>Legacy.prog`/`<Name>Legacy.spec`, and the exercise unit compiled from it,
     `ex_<Name>.*`, becomes `<Name>Legacy.*` (code testing the `ex_` prefix is patched by
     PRE_PATCHES in the same step); the CainXu2026 PBC kernel stages
     `CainXu2026.{qppm,qec,sysprog}` become `CainXu2026Kernel.*` (a stage folder's header member too);
  2. every `NN_<rest>` file or folder becomes `<rest>`.
References are rewritten as whole tokens (not preceded by a word character, `.` or `-`; not followed by a word
character), in the text files of SCOPE only; never tmp/, compiler/_scratch, build directories or caches.

usage: python scripts/rewriters/strip_name_prefixes.py [OPTIONS] check  report renames and per-file rewrite counts
       python scripts/rewriters/strip_name_prefixes.py apply SNAPSHOT   rename and rewrite; every changed text file is
                                                              copied to SNAPSHOT first, the rename map saved
       python scripts/rewriters/strip_name_prefixes.py restore SNAPSHOT undo `apply`
options: --exclude-dir D (repeatable; D keeps its names everywhere; its text follows the other renames)
         --only-dir D --prior SNAPSHOT/renames.json (a later run for D alone, after an earlier apply)
"""
from __future__ import annotations

import json
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCOPE = ['FormalRV', 'scripts', 'compiler/lib', 'compiler/bin', 'compiler/test', 'compiler/examples', 'ftq_vm',
         'docs', 'Textbook', '.github']
ROOT_FILES = ['README.md', 'AGENTS.md', 'MachineSpectable.md', 'FormalRV.lean', 'lakefile.lean', 'lakefile.toml']
SKIP_DIRS = {'_scratch', '.lake', '__pycache__', 'node_modules', '.git'}
TEXT_SUFFIXES = {'.lean', '.py', '.ml', '.mli', '.md', '.json', '.yml', '.yaml', '.txt', '.tsv', '.csv', '.sh',
                 '.toml', '.prog', '.qppm', '.qec', '.sysprog', '.machine', '.sysspec', '.inputs', '.spec', '.tex',
                 '.html', '.dune', ''}
PREFIX = re.compile(r'^(\d+)_(.+)$')
LEGACY = ['DJ', 'Grover', 'Lookup', 'MeasAdder', 'Shor']
KERNEL = 'FormalRV/Audit/CainXu2026'


def walk_scope():
    for top in SCOPE:
        for root, dirs, files in os.walk(ROOT / top):
            dirs[:] = [d for d in dirs if d not in SKIP_DIRS and not d.startswith('_build')]
            yield Path(root), dirs, files


# --exclude-dir D: nothing under D is renamed and D's own names are rewritten nowhere (D keeps its old names until
# its owner runs --only-dir D); D's text still follows the OTHER renames, so its references to outside files hold.  --only-dir D: rename only under D, rewrite D's names everywhere,
# and inside D also the names an earlier run renamed (--prior that run's SNAPSHOT/renames.json).
EXCLUDE_DIRS: list[str] = []
ONLY_DIRS: list[str] = []
PRIOR: list[tuple[str, str]] = []


def under(rel: Path, dirs: list[str]) -> bool:
    text = rel.as_posix()
    return any(text == d or text.startswith(d.rstrip('/') + '/') for d in dirs)


def renames() -> list[tuple[Path, Path]]:
    """(old, new) paths relative to ROOT, in the order they must be applied."""
    out = [(o, n) for o, n in all_renames()
           if not under(o, EXCLUDE_DIRS) and (not ONLY_DIRS or under(o, ONLY_DIRS))]
    return out


def all_renames() -> list[tuple[Path, Path]]:
    out = []
    for name in LEGACY:
        folder = Path('FormalRV/Examples') / name
        for ext in ('.prog', '.spec'):
            if (ROOT / folder / f'{name}{ext}').exists():
                out.append((folder / f'{name}{ext}', folder / f'{name}Legacy{ext}'))
        # the exercise unit `ex_<Name>` is compiled from that older source: its stages follow it
        for path in sorted((ROOT / folder).glob(f'ex_{name}.*')):
            out.append((folder / path.name, folder / f'{name}Legacy{path.suffix}'))
    for ext in ('.qppm', '.qec', '.sysprog'):
        if (ROOT / KERNEL / f'CainXu2026{ext}').exists():
            out.append((Path(KERNEL) / f'CainXu2026{ext}', Path(KERNEL) / f'CainXu2026Kernel{ext}'))
    for root, dirs, files in walk_scope():
        for n in sorted(files + dirs):
            m = PREFIX.match(n)
            if m:
                rel = (root / n).relative_to(ROOT)
                out.append((rel, rel.parent / m.group(2)))
    return out


def group(mapping: dict[str, str]) -> tuple[re.Pattern, dict[str, str]]:
    """One pass replacing whole tokens of `mapping` (longest first)."""
    alternatives = '|'.join(re.escape(o) for o in sorted(mapping, key=len, reverse=True))
    return re.compile(r'(?<![\w.-])(' + alternatives + r')(?!\w)'), mapping


def token_rules() -> list[tuple[re.Pattern, dict[str, str]]]:
    """Two passes: the collision moves first, then the prefixed stems (whose new names may equal an old
    collision name, so they must not be rewritten again)."""
    return token_rules_for(renames())


def token_rules_for(moves) -> list[tuple[re.Pattern, dict[str, str]]]:
    first = {}
    moved = {o.as_posix() for o, _ in moves}
    for name in LEGACY:
        folder = f'FormalRV/Examples/{name}'
        if any(m.startswith(folder + '/') and (f'/{name}.' in m or f'/ex_{name}.' in m) for m in moved):
            for ext in ('.prog', '.spec'):
                first[name + ext] = f'{name}Legacy{ext}'
            first['ex_' + name] = f'{name}Legacy'
    if any(m.startswith(KERNEL + '/CainXu2026.') for m in moved):
        for ext in ('.qppm', '.qec', '.sysprog'):
            first['CainXu2026' + ext] = f'CainXu2026Kernel{ext}'
    stems = {}
    for old, new in moves:
        m = PREFIX.match(old.name)
        if m:
            o, n = old.name, new.name
            for suffix in sorted({old.suffix, ''}):
                so = o[: len(o) - len(old.suffix)] if suffix == '' else o
                sn = n[: len(n) - len(new.suffix)] if suffix == '' else n
                stems[so] = sn
    return [g for g in (group(first), group(stems)) if g[1]]


# Code that recognises the exercise unit by its `ex_` prefix now recognises the `Legacy` suffix. Applied to the
# original text before the token rewrite; each must match exactly once.
PRE_PATCHES = {
    'compiler/lib/progc.ml': [
        ('  if starts_with "ex_" nm then drp 3 nm\n',
         '  if ends_with "Legacy" nm then drp_r 6 nm\n'),
        ('''      (* [!] AN EXERCISE'S SOURCE DROPS THE `ex_`: `ex_DJ` compiles
         `Examples/DJ/DJ.prog` and writes `Examples/DJ/ex_DJ.qppm`, so the two
         programs of one subject sit side by side without colliding. *)
      let base = if starts_with "ex_" nm then drp 3 nm else nm in
      "FormalRV/Examples/" ^ subject_of nm ^ "/" ^ base ^ ".prog"''',
         '''      (* [!] AN EXERCISE IS NAMED FOR ITS OLDER SOURCE: `DJLegacy` compiles
         `Examples/DJ/DJLegacy.prog` and writes `Examples/DJ/DJLegacy.qppm`, beside the
         `DJ` pipeline of the same subject. *)
      "FormalRV/Examples/" ^ subject_of nm ^ "/" ^ nm ^ ".prog"'''),
    ],
    'FormalRV/QParamSpecPPM/Surface/SourceSpecs.lean': [
        ('  if nm.startsWith "ex_" then (nm.drop 3).toString\n',
         '  if nm.endsWith "Legacy" then (nm.dropEnd 6).toString\n'),
        ('  else if nm.startsWith "ex_" then s!"FormalRV/Examples/{nm.drop 3}/{nm.drop 3}.prog"\n',
         '  else if nm.endsWith "Legacy" then s!"FormalRV/Examples/{subjectOf nm}/{nm}.prog"\n'),
    ],
    'FormalRV/Audit/CompilationApproximation_2026_09_05/CensusSourceClauseRetention.lean': [
        ('    else if nm.startsWith "ex_" then "exercise" else "primary"\n',
         '    else if nm.endsWith "Legacy" then "exercise" else "primary"\n'),
    ],
}
SELF = {'scripts/rewriters/strip_name_prefixes.py'}


def text_files():
    for root, dirs, files in walk_scope():
        for n in files:
            p = root / n
            if p.suffix in TEXT_SUFFIXES or n == 'dune' or n == 'sources':
                yield p
    for n in ROOT_FILES:
        if (ROOT / n).is_file():
            yield ROOT / n


def rewrite(text: str, rules) -> tuple[str, int]:
    total = 0
    for pattern, mapping in rules:
        text, k = pattern.subn(lambda m: mapping[m.group(1)], text)
        total += k
    return text, total


def plan():
    moves = renames()
    rules = token_rules_for(moves)
    inner = token_rules_for(moves + [(Path(o), Path(n)) for o, n in PRIOR]) if ONLY_DIRS else rules
    changes = []
    patched = set()
    for p in text_files():
        rel = p.relative_to(ROOT).as_posix()
        if rel in SELF:
            continue
        try:
            raw = p.read_bytes()
            if p.stat().st_size > 50_000_000:
                continue
            text = raw.decode('utf-8')
        except (OSError, UnicodeDecodeError):
            continue
        k0 = 0
        for old, new_text in ([] if ONLY_DIRS else PRE_PATCHES.get(rel, [])):
            variants = [old, old.replace('\n', '\r\n')]
            hits = [v for v in variants if text.count(v) == 1]
            if not hits:
                raise SystemExit(f'{rel}: pre-patch does not match exactly once: {old[:60]!r}')
            nl = '\r\n' if hits[0] != old else '\n'
            text = text.replace(hits[0], new_text.replace('\n', nl))
            k0 += 1
            patched.add(rel)
        new, k = rewrite(text, inner if under(Path(rel), ONLY_DIRS) else rules)
        k += k0
        if k:
            changes.append((p.relative_to(ROOT), k, new.encode('utf-8')))
    if not ONLY_DIRS and set(PRE_PATCHES) - patched:
        raise SystemExit(f'pre-patches not applied: {sorted(set(PRE_PATCHES) - patched)}')
    return moves, changes


def check():
    moves, changes = plan()
    print(f'{len(moves)} renames')
    for old, new in moves[:12]:
        print(f'  {old.as_posix()} -> {new.name}')
    print(f'{len(changes)} text files rewritten, {sum(k for _, k, _ in changes)} tokens')
    by_top = {}
    for rel, k, _ in changes:
        top = '/'.join(rel.parts[:2])
        by_top[top] = by_top.get(top, 0) + 1
    for top, n in sorted(by_top.items(), key=lambda x: -x[1]):
        print(f'  {top}: {n} files')


def apply(snapshot: Path):
    moves, changes = plan()
    snapshot.mkdir(parents=True, exist_ok=False)
    for rel, _, new in changes:
        kept = snapshot / 'files' / rel
        kept.parent.mkdir(parents=True, exist_ok=True)
        kept.write_bytes((ROOT / rel).read_bytes())
    (snapshot / 'renames.json').write_text(json.dumps([[o.as_posix(), n.as_posix()] for o, n in moves], indent=1))
    for rel, _, new in changes:
        (ROOT / rel).write_bytes(new)
    for old, new in moves:
        src, dst = ROOT / old, ROOT / new
        if dst.exists():
            raise SystemExit(f'{new} exists')
        src.rename(dst)
        if dst.is_dir() and (dst / 'sources').is_file():
            header_old = dst / old.name
            if header_old.exists():
                header_old.rename(dst / new.name)
            lines = (dst / 'sources').read_text(encoding='utf-8').splitlines()
            (dst / 'sources').write_bytes(''.join(
                (new.name if l == old.name else l) + '\n' for l in lines if l).encode('utf-8'))
    print(f'applied: {len(moves)} renames, {len(changes)} files rewritten; snapshot {snapshot}')


def restore(snapshot: Path):
    moves = [(Path(o), Path(n)) for o, n in json.loads((snapshot / 'renames.json').read_text())]
    for old, new in reversed(moves):
        dst, src = ROOT / old, ROOT / new
        if src.exists() and not dst.exists():
            if src.is_dir() and (src / 'sources').is_file() and (src / new.name).exists():
                (src / new.name).rename(src / old.name)
                lines = (src / 'sources').read_text(encoding='utf-8').splitlines()
                (src / 'sources').write_bytes(''.join(
                    (old.name if l == new.name else l) + '\n' for l in lines if l).encode('utf-8'))
            src.rename(dst)
    files = snapshot / 'files'
    for kept in files.rglob('*'):
        if kept.is_file():
            (ROOT / kept.relative_to(files)).write_bytes(kept.read_bytes())
    print('restored')


def options(args: list[str]) -> list[str]:
    rest = []
    i = 0
    while i < len(args):
        if args[i] in ('--exclude-dir', '--only-dir', '--prior') and i + 1 < len(args):
            value = args[i + 1].replace(chr(92), '/').rstrip('/')
            if args[i] == '--exclude-dir':
                EXCLUDE_DIRS.append(value)
            elif args[i] == '--only-dir':
                ONLY_DIRS.append(value)
            else:
                PRIOR.extend(json.loads(Path(args[i + 1]).read_text()))
            i += 2
        else:
            rest.append(args[i])
            i += 1
    return rest


if __name__ == '__main__':
    argv = options(sys.argv[1:])
    if argv == ['check']:
        check()
    elif len(argv) == 2 and argv[0] == 'apply':
        apply(Path(argv[1]))
    elif len(argv) == 2 and argv[0] == 'restore':
        restore(Path(argv[1]))
    else:
        raise SystemExit(__doc__)
