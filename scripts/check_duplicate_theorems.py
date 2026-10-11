#!/usr/bin/env python3
"""
  THE SAME THEOREM, PROVED IN N FILES.

      python3 scripts/check_duplicate_theorems.py            # ranked report
      python3 scripts/check_duplicate_theorems.py --min 3    # only names in >= 3 files
      python3 scripts/check_duplicate_theorems.py --all      # include DISTINCT rows
      python3 scripts/check_duplicate_theorems.py --name foldl_max_le   # one name, verbatim
      python3 scripts/check_duplicate_theorems.py --check    # the ratchet: exit 1 on a new copy

  `proj_conjTranspose` was proved EIGHT times in this tree, identically, in eight files that each
  needed `(BaseUCom.proj q dim b)^H = BaseUCom.proj q dim b` and none of which looked for it first.
  Every copy was the same three lines.  Nothing detected it, because a duplicate COMPILES.

  ## THE NAME IS THE WEAK SIGNAL; THE STATEMENT IS THE STRONG ONE

  Lean namespaces make `Foo.bar` and `Baz.bar` distinct, and this tree legitimately has same-named
  lemmas about different objects (a `denote_cons` per syntax, an `out_eq` per IR instance).  So a
  repeated NAME is only a prompt to look.  What decides it is whether the STATEMENTS agree.

  This script normalises each statement -- binder names erased, whitespace collapsed -- and reports
  three tiers:

      IDENTICAL   same name, same normalised statement in N files.  Duplication unless the
                  surrounding objects differ in a way the text hides.  Fix these.
      SIMILAR     same name, same constants, statements differing only in binder order or naming.
                  Usually duplication with drift -- exactly the `(q dim b)` vs `(dim w b)` shape
                  that `proj_conjTranspose` had.
      DISTINCT    same name, genuinely different statements.  Namespacing doing its job; leave.

  WARNING: NORMALISATION IS SYNTACTIC.  Two statements about different `dim`s, or about objects that
  merely print alike, can normalise equal.  IDENTICAL means "read these", not "delete one blindly".

  ## THE RATCHET (`--check`)

  The report does not stop the next copy, so `--check` compares the tree with the baseline
  `scripts/checks/duplicate_theorems_baseline.txt` and exits 1 when they differ.  Its unit is a
  NAME WITH COPIES: a theorem name that two or more files state with the same normalised statement,
  counted by the number of such files.  That is every IDENTICAL row, and also a name the report
  files under SIMILAR or DISTINCT because some other file states a different lemma under it: the
  identical copies are copies all the same, and a new one must not hide behind the tier.

      a name with copies that is not in the baseline   -> a NEW duplicate: exit 1
      more files than the baseline records             -> a new COPY: exit 1
      fewer files, or no copies any more               -> the baseline is STALE: lower or delete
                                                          the line (exit 1), so it only shrinks

  PER-EXAMPLE BOILERPLATE IS NOT EXEMPT (owner decision, 2026-10-10).  Each folder under
  `FormalRV/Examples/` states the same certificate text about its own definitions (`machine_agrees`
  in 16 of them); each repeated shape is to become one lemma over the example's data that the
  examples call.  Until then those copies are baseline lines like any other, and a new example that
  repeats one fails the check.

  THE ONE EXEMPTION is generated certificate data, `GENERATED_DATA` below:

      FormalRV/Shor/Witness/RSA2048Residue/Chunk00.lean … Chunk10.lean

  Each chunk is written by a generator (`gen_residue_certs.py`, from the instance's `instance.json`)
  and holds about 2,000 Lucas certificates and one theorem, `chunk_ok`, that checks that chunk's own
  table.  The eleven statements are the same text about eleven different tables, the number of
  chunks follows the size of the instance and not a decision of the author, and a table cannot be
  shared between chunks: there is nothing to consolidate, and a count in the baseline would only
  fail when the data is regenerated.  A name whose copies ALL lie in those files is counted in the
  summary and not ratcheted; a copy of such a theorem anywhere else is ratcheted.  The other files of
  that folder (`Logs.lean`, `Multipliers.lean`, `Primes.lean`) are not exempt.
"""
import argparse
import collections
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'checks'))
import ratchet

BASELINE = 'scripts/checks/duplicate_theorems_baseline.txt'
# Generated certificate data: the only paths whose copies are not ratcheted (see the docstring).
GENERATED_DATA = ('FormalRV/Shor/Witness/RSA2048Residue/Chunk',)

DECL = re.compile(r'^(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*'
                  r'(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.\'?!]*)')

BORING = {'ext', 'refl', 'symm', 'trans', 'comm', 'assoc'}


def statement_of(lines, i):
    """The declaration text from `theorem name` up to the proof (`:=` or trailing `by`)."""
    buf = []
    for line in lines[i:i + 40]:
        if buf and DECL.match(line):
            break
        buf.append(line)
        if re.search(r':=\s*(by)?\s*$', line) or re.search(r'\bby\s*$', line):
            break
    return ''.join(buf)


def collect(root):
    """name -> list of (path, rawStatement)."""
    where = collections.defaultdict(list)
    for dirpath, _dirnames, filenames in os.walk(root):
        for fn in sorted(filenames):
            if not fn.endswith('.lean'):
                continue
            path = os.path.join(dirpath, fn).replace(os.sep, '/')
            with open(path, encoding='utf-8', errors='replace') as fh:
                lines = fh.readlines()
            depth = 0
            for i, line in enumerate(lines):
                # PROSE INSIDE A BLOCK COMMENT MATCHES THE DECL REGEX.  This tree writes long
                # `/-! ... -/` sections; a paragraph beginning "theorem is ..." scored as a
                # declaration named `is` in 15 files.  Track comment depth first.
                if depth == 0 and not line.lstrip().startswith('--'):
                    m = DECL.match(line)
                    if m and m.group(2) not in BORING:
                        where[m.group(2)].append((path, statement_of(lines, i)))
                depth += line.count('/-') - line.count('-/')
                depth = max(depth, 0)
    return where


def normalise(stmt):
    """Erase binder names and whitespace so only the shape and the constants remain."""
    s = re.sub(r'^(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*(theorem|lemma)\s+\S+',
               '', stmt)
    s = re.sub(r'--.*', ' ', s)
    s = re.sub(r':=.*$', '', s, flags=re.S)
    s = re.sub(r'\bby\b.*$', '', s, flags=re.S)
    s = re.sub(r'[({\[]\s*[A-Za-z_][A-Za-z0-9_\' ]*\s*:', '(:', s)
    s = re.sub(r'\s+', ' ', s)
    return s.strip()


def tier(norms):
    if len(set(norms)) == 1:
        return 'IDENTICAL'
    bags = {tuple(sorted(re.findall(r'[A-Za-z_][A-Za-z0-9_.]{2,}', n))) for n in norms}
    return 'SIMILAR' if len(bags) == 1 else 'DISTINCT'


def copies(where, root=''):
    """(ratcheted, exempt): for each name that two or more files state identically, the number of
    such files; `exempt` holds the names whose copies all lie in GENERATED_DATA.  `root` is removed
    from the front of each path first."""
    ratcheted, exempt = {}, {}
    for name, occ in where.items():
        by_statement = collections.defaultdict(set)
        for path, stmt in occ:
            by_statement[normalise(stmt)].add(path[len(root):])
        clusters = [files for files in by_statement.values() if len(files) >= 2]
        live = [files for files in clusters if not all(f.startswith(GENERATED_DATA) for f in files)]
        if live:
            ratcheted[name] = sum(len(files) for files in live)
        elif clusters:
            exempt[name] = sum(len(files) for files in clusters)
    return ratcheted, exempt


def check(where, root, tiers):
    """The ratchet: 0 when the names with copies are exactly the baseline, 1 otherwise."""
    ratcheted, exempt = copies(where, root)
    baseline = {}
    for name, note in ratchet.read_baseline(BASELINE):
        baseline[name] = int(note.split()[0])
    new, stale = ratchet.compare(ratcheted, baseline)
    grew = sorted(n for n in ratcheted if n in baseline and ratcheted[n] > baseline[n])
    shrank = sorted(n for n in ratcheted if n in baseline and ratcheted[n] < baseline[n])
    for name in new:
        print('FAIL NEW duplicate: `%s` is stated identically in %d files' % (name, ratcheted[name]))
    for name in grew:
        print('FAIL new COPY: `%s` is stated identically in %d files; the baseline records %d'
              % (name, ratcheted[name], baseline[name]))
    if new or grew:
        print('     Keep one copy in the module that defines its constants and import it')
        print('     (`python scripts/check_duplicate_theorems.py --name <name>` shows the copies).')
        print('     Adding to %s is a decision for the owner, not a fix.' % BASELINE)
    for name in shrank:
        print('FAIL STALE baseline: `%s` has %d copies now, the baseline records %d; lower the number'
              % (name, ratcheted[name], baseline[name]))
    for name in stale:
        print('FAIL STALE baseline: `%s` has no copies any more; delete its line' % name)
    if shrank or stale:
        print('     %d line(s) of %s to shrink.' % (len(shrank) + len(stale), BASELINE))
    ok = not (new or grew or shrank or stale)
    detail = ('%d names with copies (%d files), baseline %d; %d name(s) only in generated data chunks, not ratcheted; '
              'report tiers: %d identical, %d similar'
              % (len(ratcheted), sum(ratcheted.values()), len(baseline), len(exempt),
                 tiers['IDENTICAL'], tiers['SIMILAR']))
    if ok:
        print('duplicate-theorem ratchet OK: ' + detail)
    ratchet.summary('duplicate lemmas', ok, detail)
    return 0 if ok else 1


def main():
    ratchet.utf8_stdout()
    ap = argparse.ArgumentParser()
    ap.add_argument('--min', type=int, default=2)
    ap.add_argument('--all', action='store_true')
    ap.add_argument('--name')
    ap.add_argument('--root', default='FormalRV')
    ap.add_argument('--check', action='store_true',
                    help='the ratchet over the whole tree (ignores --root and --min)')
    args = ap.parse_args()

    if args.check:
        root = ratchet.ROOT.replace(os.sep, '/') + '/'
        where = collect(root + 'FormalRV')
        tiers = collections.Counter(
            tier([normalise(s) for _, s in occ]) for occ in where.values() if len({p for p, _ in occ}) >= 2)
        return check(where, root, tiers)

    where = collect(args.root)

    if args.name:
        for path, stmt in where.get(args.name, []):
            print('===== ' + path)
            print(stmt.rstrip())
            print('  [normalised] ' + normalise(stmt))
        return 0

    rows = []
    for name, occ in where.items():
        files = sorted({p for p, _ in occ})
        if len(files) < args.min:
            continue
        rows.append((tier([normalise(s) for _, s in occ]), len(files), name, files))

    order = {'IDENTICAL': 0, 'SIMILAR': 1, 'DISTINCT': 2}
    rows.sort(key=lambda r: (order[r[0]], -r[1], r[2]))

    counts = collections.Counter(r[0] for r in rows)
    print('theorem/lemma names scanned : %d' % len(where))
    print('names in >= %d files        : %d' % (args.min, len(rows)))
    print('  IDENTICAL statements      : %d   <- fix these' % counts['IDENTICAL'])
    print('  SIMILAR   (binder drift)  : %d' % counts['SIMILAR'])
    print('  DISTINCT  (namespacing)   : %d' % counts['DISTINCT'])
    print()
    shown = rows if args.all else [r for r in rows if r[0] != 'DISTINCT']
    for t, n, name, files in shown:
        print('%-9s %2d x  %s' % (t, n, name))
        for f in files:
            print('              %s' % f)
    if not args.all:
        print()
        print('(DISTINCT rows hidden; --all to see them)')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
