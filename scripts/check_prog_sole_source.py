#!/usr/bin/env python3
"""
THE FIVE PARAMETRIC PROGRAMS MAY BE DEFINED ONLY BY THEIR `.prog` FILES.

Owner's rule: `Exercise/programs/<P>.prog` is the ONE definition of program `<P>`; Lean may only
PARSE it.  `FormalRV/QParamSpec/Programs.lean` therefore declares each program with `prog_def`, and this
script is what stops a hand-written Lean term from creeping back in.

WHY A SCRIPT AND NOT A THEOREM.  "No Lean definition of `dj` exists" is a statement ABOUT THE
SOURCE TEXT, not about any term, so no Lean theorem can express it: a second definition would
simply be a second constant, and nothing inside the logic objects to that.  The check has to live
outside the logic.  Same reasoning as `scripts/check_semantics_rails.py`.

⚠ SELF-TEST FIRST.  A detector that silently matches nothing is worse than no detector, so the
script proves on a synthetic sample that it FIRES before it is allowed to pass on the real tree —
the pattern this repo already uses for its other guards.

EXIT 0 = the `.prog` files are the sole source.  EXIT 1 = a program is defined in Lean.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROGRAMS = ["dj", "grover", "measAdder", "lookup", "shor"]

# `def dj : Circ := …` / `def dj :=` / `abbrev dj : Circ := …` / `noncomputable def dj …`
DEF_RE = {
    p: re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                  r"(?:def|abbrev)\s+" + re.escape(p) + r"\b")
    for p in PROGRAMS
}
QPROG_RE = {
    p: re.compile(r"^\s*prog_def\s+" + re.escape(p) + r"\b") for p in PROGRAMS
}


def scan(text):
    """Return {program: [(lineno, line)]} for Lean-side definitions, ignoring prog_def."""
    hits = {}
    for i, line in enumerate(text.splitlines(), 1):
        for p in PROGRAMS:
            if QPROG_RE[p].match(line):
                continue
            if DEF_RE[p].match(line):
                hits.setdefault(p, []).append((i, line.rstrip()))
    return hits


def self_test():
    """The detector must FIRE on a hand-written definition and NOT on a `prog_def`."""
    bad = "namespace X\ndef dj : Circ :=\n  Circ.skip\nend X\n"
    good = "namespace X\nprog_def dj        from \"programs/DJ.prog\"\nend X\n"
    if "dj" not in scan(bad):
        print("SELF-TEST FAILED: the detector did not fire on a hand-written `def dj`.")
        return False
    if scan(good):
        print("SELF-TEST FAILED: the detector fired on a legitimate `prog_def`.")
        return False
    return True


def main():
    if not self_test():
        return 1
    print("  self-test OK: the detector fires on `def dj`, not on `prog_def dj`")

    # Only `FormalRV/QParamSpec/` is in scope. `FormalRV/` is the frozen shared library; its `shorProgram`
    # and gadget definitions are NOT the exercise's five programs and are not covered by this rule.
    offenders = []
    for f in sorted((ROOT / "FormalRV" / "QParamSpec").rglob("*.lean")):
        try:
            text = f.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as e:
            print(f"  ! could not read {f}: {e}")
            return 1
        for p, hits in scan(text).items():
            for lineno, line in hits:
                offenders.append((f.relative_to(ROOT).as_posix(), lineno, p, line))

    if offenders:
        print("\n**  A PARAMETRIC PROGRAM IS DEFINED IN LEAN.  The `.prog` file must be the only")
        print("**  definition — a second one is a source of truth that can be edited to make a")
        print("**  proof pass, which is precisely what this rule exists to prevent.\n")
        for path, lineno, prog, line in offenders:
            print(f"  {path}:{lineno}: `{prog}` is defined here")
            print(f"      {line.strip()}")
        print("\n  Replace it with:  prog_def <name> from \"programs/<P>.prog\"")
        return 1

    print(f"  OK: none of {PROGRAMS} is defined in Lean under FormalRV/QParamSpec/ "
          f"— the .prog files are the sole source")
    return 0


if __name__ == "__main__":
    sys.exit(main())
