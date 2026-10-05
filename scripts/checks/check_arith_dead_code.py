#!/usr/bin/env python3
"""check_arith_dead_code.py — WHAT UNDER `FormalRV/Arithmetic/` IS DEAD, BY CONSUMER COUNT.

  ★★ THE RULE THIS EXISTS TO ENFORCE: **delete by CONSUMER COUNT, never by docstring.**  A file
  whose header says "legacy", "deprecated", "do not use" or "superseded" is evidence of an INTENT,
  not of the absence of consumers — and the reverse is just as common: a file nobody has ever
  labelled can have zero importers.  Only the import graph and the identifier graph decide.

  ★ WHAT IS MEASURED, per subtree:
      IMPORTERS   modules OUTSIDE the subtree that `import` one of its modules
      MENTIONS    word-boundary-exact uses of its declared names, from outside the subtree
    A subtree is DEAD only when BOTH are zero.  ⚠ Either alone is insufficient: a namespace can be
    reached through `open` without an `import` line naming it (a re-export), and an `import` with
    no mention is a dependency that costs build time but no semantics — different problems.

  ⚠⚠ `open <Namespace>` COUNTS AS A CONSUMER even when nothing from it is used, because deleting
  the namespace breaks the `open`.  `PLAN_ARITHMETIC_PORT.md` §S9 records exactly this: the
  `ModAddReg` blast radius is FIVE files, not one — `Instances.lean` is the only direct import, but
  two more carry `open FormalRV.Arithmetic.ModAddReg` and two reference the subtree.

  ⚠ `.claude/worktrees/` is excluded by construction: only `FormalRV/`, `Exercise/` and `scripts/`
  are scanned.  A duplicate tree there doubles every raw grep count.

  usage:  python scripts/checks/check_arith_dead_code.py [subtree ...]
          default: the PLAN §S9 candidates.  Exit 0 always — this REPORTS, it does not gate.
"""
import io, os, re, sys, collections

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SCAN_ROOTS = ["FormalRV", "Exercise", "scripts"]

DEFAULT = [
    "FormalRV/Arithmetic/ControlledModAdd",
    "FormalRV/Arithmetic/ModAddReg",
    "FormalRV/Arithmetic/ModMult/Internal/QStart.lean",
    "FormalRV/Arithmetic/RCIR.lean",
]

DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+'
                  r'|unsafe\s+)*(?:def|abbrev|theorem|lemma|structure|inductive|class|instance)\s+'
                  r'([A-Za-z_][A-Za-z0-9_.\']*)')
NAMESPACE = re.compile(r'^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.\']*)')
IMPORT = re.compile(r'^\s*import\s+([A-Za-z_][A-Za-z0-9_.\']*)')

# ★ ordinary English / Lean words that a subtree happens to declare as a field or lemma name.
#   Matched as bare words these hit most of the repository and drown the real signal — `must` and
#   `none`, both declared inside `ControlledModAdd`, alone matched 745 and 534 files.
#   ⚠ Written out, not inferred: "looks like a word" is not decidable, and a silent heuristic here
#   would be this script inventing findings for the third time.
STOPWORDS = {
    'must', 'none', 'some', 'all', 'any', 'spec', 'carry', 'bits', 'width', 'cost', 'size',
    'value', 'state', 'step', 'total', 'left', 'right', 'top', 'run', 'apply', 'circuit',
    'input', 'output', 'target', 'read', 'flag', 'base', 'main', 'correct', 'ok', 'get', 'set',
}


def all_files():
    out = []
    for r in SCAN_ROOTS:
        base = os.path.join(ROOT, r)
        if not os.path.isdir(base):
            continue
        for dp, dirs, fs in os.walk(base):
            dirs[:] = [d for d in dirs if d not in ('.lake', '.claude')]
            for f in fs:
                if f.endswith(('.lean', '.py')):
                    out.append(os.path.join(dp, f))
    return out


def modname(path):
    rel = os.path.relpath(path, ROOT).replace(os.sep, '/')
    return rel[:-5].replace('/', '.') if rel.endswith('.lean') else None


def subtree_files(spec):
    p = os.path.join(ROOT, spec.replace('/', os.sep))
    if os.path.isfile(p):
        return [p]
    out = []
    for dp, _, fs in os.walk(p):
        for f in sorted(fs):
            if f.endswith('.lean'):
                out.append(os.path.join(dp, f))
    return out


def main():
    specs = sys.argv[1:] or DEFAULT
    everything = all_files()

    for spec in specs:
        files = subtree_files(spec)
        if not files:
            print("%-52s MISSING — nothing to measure" % spec)
            continue
        inside = set(files)
        mods = {modname(f) for f in files if modname(f)}
        names, spaces, nlines = set(), set(), 0
        for f in files:
            txt = io.open(f, encoding='utf-8', errors='replace').read()
            nlines += txt.count('\n')
            for ln in txt.split('\n'):
                m = DECL.match(ln)
                if m:
                    names.add(m.group(1).split('.')[-1])
                m = NAMESPACE.match(ln)
                if m:
                    spaces.add(m.group(1))

        # ⚠⚠ A BARE NAME IS NOT EVIDENCE.  The first version of this script matched every declared
        #    name as a plain word, and `ControlledModAdd` — which declares `carry`, `spec`, `bits`
        #    and friends — came back with **1469 mentioners**, i.e. most of the repository.  A
        #    checker that invents findings is as bad as one that misses them.
        #    ⇒ A bare mention counts ONLY for a name declared NOWHERE ELSE.  Names that are also
        #      declared outside are counted only in QUALIFIED form (`Namespace.name`), which is
        #      unambiguous.
        outside_names, outside_spaces = set(), set()
        for f in everything:
            if f in inside or not f.endswith('.lean'):
                continue
            for ln in io.open(f, encoding='utf-8', errors='replace').read().split('\n'):
                m = DECL.match(ln)
                if m:
                    outside_names.add(m.group(1).split('.')[-1])
                m = NAMESPACE.match(ln)
                if m:
                    outside_spaces.add(m.group(1))
        # ⚠⚠ …AND A SHARED NAMESPACE IS NOT EVIDENCE EITHER.  `RCIR.lean` and `QStart.lean` both
        #    open `namespace FormalRV.BQAlgo`, which 827 files across the repo also `open` — but
        #    that namespace is declared by dozens of files, so deleting either one leaves it
        #    standing and every `open` keeps working.  Only a namespace THIS SUBTREE SOLELY
        #    DECLARES makes an `open` a consumer.  (Third false-positive class in this script.)
        sole_spaces = spaces - outside_spaces
        # ⚠⚠ …AND EVEN A SUBTREE-UNIQUE NAME IS NOT EVIDENCE IF IT IS AN ORDINARY WORD.
        #    `ControlledModAdd` declares fields called `must` and `none`; matched as bare words they
        #    hit **745** and **534** files respectively — the prose of the whole repository — which
        #    is how the second version of this script still reported 1008 mentioners.  The stoplist
        #    is written out rather than inferred, because "looks like a word" is not decidable and a
        #    silent heuristic here would be a checker inventing findings again.
        #    ★ A stopped name is not ignored: it is reported separately, so nothing is hidden.
        stop = names & STOPWORDS
        unique = (names - outside_names) - stop
        shared = names & outside_names

        importers, mentioners, openers = collections.Counter(), collections.Counter(), set()
        for f in everything:
            if f in inside:
                continue
            txt = io.open(f, encoding='utf-8', errors='replace').read()
            rel = os.path.relpath(f, ROOT).replace(os.sep, '/')
            for ln in txt.split('\n'):
                m = IMPORT.match(ln)
                if m and m.group(1) in mods:
                    importers[rel] += 1
            for sp in sole_spaces:
                # ⚠ an `open` is a CONSUMER only when THIS SUBTREE IS THE SOLE DECLARER of the
                #   namespace — otherwise deleting the subtree leaves the namespace standing and
                #   the `open` keeps working.
                if re.search(r'\bopen\b[^\n]*\b' + re.escape(sp) + r'\b', txt):
                    openers.add(rel)
            for nm in unique:
                if re.search(r'(?<![A-Za-z0-9_.\'])' + re.escape(nm) + r'(?![A-Za-z0-9_\'])', txt):
                    mentioners[rel] += 1
            for nm in shared:
                for sp in spaces:
                    if re.search(r'(?<![A-Za-z0-9_\'])' + re.escape(sp + '.' + nm)
                                 + r'(?![A-Za-z0-9_\'])', txt):
                        mentioners[rel] += 1
                        break

        print()
        print("=" * 100)
        print("%s   %d file(s), %d lines, %d declared name(s), %d namespace(s)"
              % (spec, len(files), nlines, len(names), len(spaces)))
        print("  names: %d distinctive-and-unique, %d also declared elsewhere (counted only "
              "QUALIFIED), %d stopped as ordinary words%s"
              % (len(unique), len(shared), len(stop),
                 (": " + ", ".join(sorted(stop))) if stop else ""))
        print("  IMPORTERS (outside): %d   %s"
              % (len(importers), ', '.join(sorted(importers)[:6]) or '-'))
        print("  `open`ers (outside): %d   %s" % (len(openers), ', '.join(sorted(openers)[:6]) or '-'))
        print("  MENTIONERS (outside): %d  %s"
              % (len(mentioners), ', '.join(sorted(mentioners)[:6]) or '-'))
        blast = sorted(set(importers) | set(openers) | set(mentioners))
        if not blast:
            print("  ⇒ DEAD: no importer, no `open`, no mention outside the subtree.  Safe to delete.")
        else:
            print("  ⇒ ALIVE: blast radius is %d file(s):" % len(blast))
            for b in blast:
                tag = []
                if b in importers: tag.append("import")
                if b in openers: tag.append("open")
                if b in mentioners: tag.append("mentions x%d" % mentioners[b])
                print("        %-64s %s" % (b, ', '.join(tag)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
