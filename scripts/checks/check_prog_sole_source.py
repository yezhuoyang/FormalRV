#!/usr/bin/env python3
"""
THE FIVE PARAMETRIC PROGRAMS MAY BE DEFINED ONLY BY THEIR `.prog` FILES.

Owner's rule: `Exercise/programs/<P>.prog` is the ONE definition of program `<P>`; Lean may only
PARSE it.  `FormalRV/QParamSpec/Programs.lean` therefore declares each program with `prog_def`, and this
script is what stops a hand-written Lean term from creeping back in.

WHY A SCRIPT AND NOT A THEOREM.  "No Lean definition of `dj` exists" is a statement ABOUT THE
SOURCE TEXT, not about any term, so no Lean theorem can express it: a second definition would
simply be a second constant, and nothing inside the logic objects to that.  The check has to live
outside the logic.  Same reasoning as `scripts/checks/check_semantics_rails.py`.

⚠ SELF-TEST FIRST.  A detector that silently matches nothing is worse than no detector, so the
script proves on a synthetic sample that it FIRES before it is allowed to pass on the real tree —
the pattern this repo already uses for its other guards.

EXIT 0 = the `.prog` files are the sole source.  EXIT 1 = a program is defined in Lean.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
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
    good = "namespace X\nprog_def dj        from \"programs/DJLegacy.prog\"\nend X\n"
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

    # `FormalRV/QParamSpec/` AND `FormalRV/Examples/` are in scope.  The rest of `FormalRV/` is the
    # frozen shared library; its `shorProgram` and gadget definitions are NOT the exercise's five
    # programs and are not covered by this rule.
    #
    # WARNING: THIS GATE'S SCOPE HAS COLLAPSED ONCE.  The five files it exists to police lived in
    # FormalRV/QParamSpec/ until they moved to FormalRV/Examples/<Example>/.  A ratchet that rglobs
    # a directory its inputs have left scans an EMPTY SET and still prints OK.  So the scan asserts
    # its own coverage below rather than trusting the roots.
    roots = [ROOT / "FormalRV" / "QParamSpec", ROOT / "FormalRV" / "Examples"]
    scanned = sorted(p for r in roots for p in r.rglob("*.lean"))
    if len(scanned) < 100:
        print(f"\n**  SCOPE COLLAPSE: only {len(scanned)} .lean files under {[r.name for r in roots]}.")
        print("**  This gate is scanning almost nothing and its OK would be meaningless.")
        return 1
    for prog in PROGRAMS:
        if not any(f"prog_def {prog} " in p.read_text(encoding="utf-8", errors="ignore")
                   for p in scanned):
            print(f"\n**  SCOPE COLLAPSE: no `prog_def {prog}` anywhere in scope.  The file that")
            print(f"**  declares `{prog}` has moved out from under this gate; fix `roots`.")
            return 1
    print(f"  coverage: {len(scanned)} .lean files, all five `prog_def`s in scope")

    offenders = []
    for f in scanned:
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

    print(f"  OK: none of {PROGRAMS} is defined in Lean under FormalRV/QParamSpec/ or "
          f"FormalRV/Examples/ — the .prog files are the sole source")
    return 0


if __name__ == "__main__":
    sys.exit(main())
