#!/usr/bin/env python3
"""check_orphan_docstring.py — A `/-- … -/` WITH NO DECLARATION UNDER IT IS A PARSE ERROR.

  ★★ WHY THIS EXISTS.  Three times on 2026-08-23 a shared `.lean` file was COMMITTED in a
  non-compiling state, and every time it was the same defect: a doc comment left behind when its
  declaration moved elsewhere.  Lean reports it as

      unexpected token '/--'; expected 'lemma'

  which names neither the orphan nor the file it came from, and blocks EVERY downstream module —
  `Audit/Vanilla/Proof.lean:1333` cost two sessions about forty minutes between them.

  ★ It is the mechanical residue of consolidation work: move `def bitN` to a shared file, forget
  its `/-- the Nat reading of `bit`. -/`, and the next build dies three files away.  As the
  `FormalRV/Arithmetic/` port keeps hoisting `DefEnv`-general lemmas onto `CorpusRail`, this will
  keep happening.  It is cheap to detect and expensive to hit.

  ★ WHAT COUNTS AS ATTACHED.  After a `/-- … -/`, skipping blank lines and `--` line comments, the
  next line must begin a declaration — optionally behind `@[…]` attributes or a modifier
  (`private`, `protected`, `noncomputable`, `partial`, `unsafe`, `scoped`, `local`).

  ⚠⚠ `set_option … in` BETWEEN A DOCSTRING AND ITS DECLARATION IS ALSO A PARSE ERROR, and it is
  reported separately because the fix is different: the `set_option … in` must come FIRST, ABOVE
  the docstring.  (Measured the hard way while adding `maj3_value_gen`.)

  ⚠ `/-! … -/` module/section docs are NOT checked: they are legal standalone, which is exactly
  why the orphaned `/-- … -/` is easy to introduce by analogy.

  usage:  python scripts/checks/check_orphan_docstring.py [path ...]        default: FormalRV/ Exercise/
  exit 1 if any orphan is found.
"""
import io, os, re, sys

# ⚠ Windows consoles default to cp1252 and every line we print may quote Lean source
#   (`←`, `★`, `⟨⟩`).  Without this the script dies in `print`, not in the check.
try:
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')
except Exception:
    pass

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DEFAULT_ROOTS = ["FormalRV", "Exercise"]

DECL = re.compile(
    r'^\s*(?:@\[[^\]]*\]\s*)*'
    r'(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+|scoped\s+|local\s+)*'
    r'(?:def|theorem|lemma|abbrev|instance|structure|inductive|class|example|opaque|axiom|'
    r'macro|macro_rules|syntax|elab|elab_rules|notation|deriving|alias|declare_syntax_cat|'
    r'register_simp_attr|initialize|builtin_initialize)\b')
SETOPT = re.compile(r'^\s*set_option\b.*\bin\s*$')
ATTR_ONLY = re.compile(r'^\s*@\[[^\]]*\]\s*$')

# ⚠⚠ A DOCSTRING ON A STRUCTURE FIELD OR AN INDUCTIVE CONSTRUCTOR IS LEGAL AND COMMON.
#   The first cut of this script did not know that and reported 1599 "orphans" across 2400 files —
#   `SysProg.lean`'s every `| forRange`, `Machine.lean`'s every `factoryCount : Nat`.  A checker
#   whose output is 99% noise is worse than no checker: it trains you to skip the real one.
CTOR = re.compile(r'^\s*\|\s*\w')                                  # | allocAncilla
FIELD = re.compile(r"^\s+\w[\w'!?]*\s*(?:\([^)]*\)\s*|\{[^}]*\}\s*|\[[^\]]*\]\s*)*:")  # qubits : List Site
CONT = re.compile(r'^\s*(?:where|deriving|extends|with)\b')


def lean_files(paths):
    out = []
    for p in paths:
        full = os.path.join(ROOT, p) if not os.path.isabs(p) else p
        if os.path.isfile(full) and full.endswith('.lean'):
            out.append(full)
            continue
        for dp, dirs, fs in os.walk(full):
            dirs[:] = [d for d in dirs if d not in ('.lake', '.claude')]
            for f in sorted(fs):
                if f.endswith('.lean'):
                    out.append(os.path.join(dp, f))
    return sorted(out)


def scan(path):
    """(line, kind, text) for each orphaned or mis-ordered docstring."""
    L = io.open(path, encoding='utf-8', errors='replace').read().split('\n')
    out, i, n = [], 0, len(L)
    while i < n:
        s = L[i].lstrip()
        if not s.startswith('/--'):
            i += 1
            continue
        start = i
        # find the end of the doc comment (it may be a one-liner)
        depth = L[i].count('/-') - L[i].count('-/')
        j = i
        while depth > 0 and j + 1 < n:
            j += 1
            depth += L[j].count('/-') - L[j].count('-/')
        # ⚠ A ONE-LINE `/-- doc -/ def f := …` puts the declaration AFTER the closing `-/` on the
        #   SAME line.  Looking only at the next line called three of `HBandColumn.lean`'s
        #   perfectly good definitions orphans.
        tail_after_close = L[j].split('-/', 1)[1] if '-/' in L[j] else ''
        if tail_after_close.strip():
            i = j + 1
            continue
        # the first meaningful line after it
        k = j + 1
        while k < n:
            t = L[k].strip()
            if t == '' or t.startswith('--') or ATTR_ONLY.match(L[k]):
                k += 1
                continue
            break
        if k >= n:
            out.append((start + 1, 'ORPHAN (end of file)', L[start].strip()[:70]))
        elif SETOPT.match(L[k]):
            out.append((start + 1, 'SET_OPTION AFTER DOCSTRING', L[k].strip()[:70]))
        elif L[k].lstrip().startswith('/--') or L[k].lstrip().startswith('/-!'):
            out.append((start + 1, 'ORPHAN (next is another comment)', L[start].strip()[:70]))
        elif not (DECL.match(L[k]) or CTOR.match(L[k]) or FIELD.match(L[k])
                  or CONT.match(L[k])):
            out.append((start + 1, 'ORPHAN (no declaration)', L[k].strip()[:70]))
        i = j + 1
    return out


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('-')]
    files = lean_files(args or DEFAULT_ROOTS)
    bad = 0
    for f in files:
        hits = scan(f)
        if not hits:
            continue
        rel = os.path.relpath(f, ROOT).replace(os.sep, '/')
        for ln, kind, txt in hits:
            bad += 1
            print("%s:%d  %-32s %s" % (rel, ln, kind, txt))
    print()
    print("check_orphan_docstring — %d file(s) scanned, %d finding(s)" % (len(files), bad))
    if bad:
        print("  ⚠ A `/-- … -/` with no declaration under it is a PARSE ERROR that reports as")
        print("    \"unexpected token '/--'; expected 'lemma'\" and blocks every downstream module.")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
