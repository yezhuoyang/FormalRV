#!/usr/bin/env python3
"""
  THE SAME THEOREM, PROVED IN N FILES.

      python3 scripts/check_duplicate_theorems.py            # ranked report
      python3 scripts/check_duplicate_theorems.py --min 3    # only names in >= 3 files
      python3 scripts/check_duplicate_theorems.py --all      # include DISTINCT rows
      python3 scripts/check_duplicate_theorems.py --name foldl_max_le   # one name, verbatim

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
"""
import argparse
import collections
import os
import re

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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--min', type=int, default=2)
    ap.add_argument('--all', action='store_true')
    ap.add_argument('--name')
    ap.add_argument('--root', default='FormalRV')
    args = ap.parse_args()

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
