#!/usr/bin/env python3
"""check_spec_one_home — the spec LANGUAGE has one home; refuse a second of anything.

`check_one_grammar.py` pins one parser and one printer for the PROGRAM surface.  This is the
same guard for the SPEC surface, and it exists because the failure mode is silent: a lane that
adds its own `SProp2`, its own `holdsAt`, or its own little `parseRequires` still BUILDS, and
nothing in the logic objects to a second definition.  Only a check over the SOURCE TEXT can say
"there must be exactly one".

Refuses, under FormalRV/QParamSpec/:
  * a second `inductive SProp` / `inductive CmpOp` / `inductive SExpr` (a parallel expr language)
  * a second interpreter — any `SProp … : Prop` definition other than the two in SpecAst.lean
  * a second spec parser (`parseSProp` / `parseSpecBlock` outside Parser.lean)
  * a second spec printer (`renderSProp` / `renderSpec` outside Show.lean)
  * a second reflection command (`spec_def` syntax outside FromProg.lean)

Self-tests every detector on a synthetic sample first, so a broken detector cannot pass silently.
Exit 0 = one home.  Exit 1 = duplication, with the offending file and line.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
EX = ROOT / "FormalRV" / "QParamSpec"
EX_EXTRA = ROOT / "FormalRV" / "Examples"

HOME = {
    "SProp inductive":  ("Core/SpecAst.lean", re.compile(r"^inductive\s+SProp\b", re.M)),
    "CmpOp inductive":  ("Core/SpecAst.lean", re.compile(r"^inductive\s+CmpOp\b", re.M)),
    "interpreter":      ("Core/SpecAst.lean", re.compile(r"^def\s+SProp\.holds(?:In)?\b", re.M)),
    "scope check":      ("Core/SpecAst.lean", re.compile(r"^def\s+SProp\.(?:freeVars|arrSyms)\b", re.M)),
    "spec parser":      ("Parser.lean",       re.compile(r"^(?:partial\s+)?def\s+parse(?:SProp|SpecBlock)\b", re.M)),
    "spec printer":     ("Show.lean",         re.compile(r"^(?:partial\s+)?def\s+render(?:SProp|Spec)\b", re.M)),
    "spec_def command": ("FromProg.lean",     re.compile(r'syntax\s*\(name\s*:=\s*specDef\)', re.M)),
}

# A parallel expression language is banned outright, anywhere under FormalRV/QParamSpec/.
BANNED = {
    "SExpr inductive (arithmetic is GExpr — see SpecAst.lean §0.1 rule 2)":
        re.compile(r"^inductive\s+SExpr\b", re.M),
    "second interpreter (SProp.holds' / holdsAt — see §0.1 rule 3)":
        re.compile(r"^def\s+SProp\.(?:holds'|holdsAt|denote|interp)\b", re.M),
}


def lean_files():
    return sorted(p for p in list(EX.rglob("*.lean")) + list(EX_EXTRA.rglob("*.lean")))


def self_test():
    """Every detector must fire on a synthetic positive and stay silent on a negative."""
    fired = 0
    for label, (_home, rx) in HOME.items():
        pos = {
            "SProp inductive": "inductive SProp where\n",
            "CmpOp inductive": "inductive CmpOp where\n",
            "interpreter": "def SProp.holdsIn : X := y\n",
            "scope check": "def SProp.freeVars (b : List String) : X := y\n",
            "spec parser": "partial def parseSProp (s : String) : X := y\n",
            "spec printer": "def renderSProp (p : SProp) : String := s\n",
            "spec_def command": 'syntax (name := specDef) "spec_def " ident : command\n',
        }[label]
        if not rx.search(pos):
            print(f"  SELF-TEST FAILED: detector {label!r} did not fire on its own sample")
            return False
        if rx.search("-- nothing here\ndef unrelated : Nat := 0\n"):
            print(f"  SELF-TEST FAILED: detector {label!r} fired on a negative sample")
            return False
        fired += 1
    for label, rx in BANNED.items():
        sample = ("inductive SExpr where\n" if "SExpr" in label
                  else "def SProp.holdsAt : X := y\n")
        if not rx.search(sample):
            print(f"  SELF-TEST FAILED: banned-detector {label!r} did not fire")
            return False
        fired += 1
    print(f"  self-test OK: {fired} detector(s), all fired on the synthetic sample")
    return True


def main():
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    if not EX.is_dir():
        print(f"check_spec_one_home: no {EX} — nothing to check")
        return 0
    if not self_test():
        return 1

    problems = []
    files = lean_files()

    for label, (home, rx) in HOME.items():
        hits = []
        for p in files:
            txt = p.read_text(encoding="utf-8", errors="replace")
            for m in rx.finditer(txt):
                ln = txt[: m.start()].count("\n") + 1
                hits.append((p.relative_to(EX).as_posix(), ln, m.group(0).strip()))
        if not hits:
            problems.append(f"{label}: MISSING — expected in FormalRV/QParamSpec/{home}")
            continue
        strays = [h for h in hits if h[0] != home]
        for f, ln, txt in strays:
            problems.append(
                f"{label}: SECOND DEFINITION at FormalRV/QParamSpec/{f}:{ln} — `{txt}`\n"
                f"      the one home is FormalRV/QParamSpec/{home}. Extend it there; see SpecAst.lean §0.1.")

    for label, rx in BANNED.items():
        for p in files:
            txt = p.read_text(encoding="utf-8", errors="replace")
            for m in rx.finditer(txt):
                ln = txt[: m.start()].count("\n") + 1
                problems.append(f"BANNED {label}: FormalRV/QParamSpec/{p.relative_to(EX).as_posix()}:{ln}")

    if problems:
        print("check_spec_one_home: REFUSED\n")
        for pr in problems:
            print("  " + pr)
        return 1

    print(f"  OK: {len(files)} Lean file(s) under FormalRV/QParamSpec/ — "
          f"1 SProp, 1 interpreter, 1 spec parser, 1 spec printer, 1 spec_def.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
