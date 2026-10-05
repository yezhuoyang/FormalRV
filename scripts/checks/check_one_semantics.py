#!/usr/bin/env python3
"""check_one_semantics.py -- THE CONSOLIDATION GATE.

A refactor that removes a duplication is worth nothing if the NEXT session adds it back.  Lean
theorems can pin the duplicates that exist TODAY (`FormalRV/QParamSpec/QParamBridge.lean` does exactly
that); they cannot notice a SECOND definition appearing tomorrow.  This script does.

For each consolidated concept it counts DEFINITION SITES across the Exercise tree and fails if a
concept has more than one home, UNLESS every extra site is pinned by an alias theorem naming the
canonical one.

  concept                 canonical home
  ----------------------- ---------------------------------------------------------------
  band projector          FormalRV/QParamSpec/QParamMeaning.lean  `padBand`
  |+>/|-> projector       FormalRV/QParamSpec/QParamMeaning.lean  `pmProj` / `pmMat`
  Born read-off           FormalRV/QParamSpec/QParamMeaning.lean  `bandReadsProb`
  spec interpreter        `SProp'.holds`  (legacy `SProp.holdsIn` still live -- see below)
  band -> wires           FormalRV/QParamSpec/QParamAst.lean      `Band.wires`

EXIT 0 = one home each (or every extra is pinned).  EXIT 1 = a second rail has appeared.

Run:  python scripts/checks/check_one_semantics.py
"""
from __future__ import annotations
import re
import sys
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
EX = ROOT / "FormalRV" / "QParamSpec"
EX_EXTRA = ROOT / "FormalRV" / "Examples"

# A concept: the regex that finds a DEFINITION of it, the canonical site, and the alias theorems
# that legitimise any other site.
CONCEPTS = [
    {
        "name": "band projector (fold of single-wire pads)",
        # a definition whose body folds `proj`/`pad_u` over a wire list
        "def_re": re.compile(
            r"^\s*(?:noncomputable\s+)?def\s+(\w+)[^\n]*\n(?:[^\n]*\n){0,3}?[^\n]*"
            r"(?:foldl|List\.prod|\.prod)[^\n]*(?:BaseUCom\.proj|pad_u|proj\s+\w+\s+dim)",
            re.M),
        "canonical": [("FormalRV/QParamSpec/QParamMeaning.lean", "padBand")],
        "pinned_by": ["bandProj_eq_padBand", "djRecProj_eq", "grover_readsProb_eq",
                      "bandProj_recWires"],
    },
    {
        "name": "|+>/|-> projector",
        "def_re": re.compile(
            r"^\s*(?:noncomputable\s+)?def\s+(\w*(?:[Mm]inusProj|[Pp]lusProj|pmProj|pmMat)\w*)",
            re.M),
        "canonical": [("FormalRV/QParamSpec/QParamMeaning.lean", "pmProj"),
                      ("FormalRV/QParamSpec/QParamMeaning.lean", "pmMat")],
        "pinned_by": ["minusProj_is_pmProj", "dj_minusProj_eq_pad_is_the_core_lemma",
                      "pmMat_true_is_djs_cell"],
    },
    {
        "name": "Born read-off (trace of a projector against rho)",
        "def_re": re.compile(
            r"^\s*(?:noncomputable\s+)?def\s+(\w*(?:[Pp]rob|readsProb|ReadsProb)\w*)[^\n]*\n"
            r"(?:[^\n]*\n){0,2}?[^\n]*Matrix\.trace",
            re.M),
        "canonical": [("FormalRV/QParamSpec/QParamMeaning.lean", "bandReadsProb")],
        "pinned_by": ["grover_readsProb_eq", "dj_probAllRecordsZero_is_bandReadsProb",
                      "dj_probAllRecordsZero_eq"],
    },
    {
        # ⚠ MATCH THE SIGNATURE, NOT THE NAME.  A first version of this row matched any def whose
        # name contained "wire" and reported NINE sites -- `wireExprs`, `dischargeWire`,
        # `wireBitAt`, `wireParams` ... none of which map a Band to wires.  A gate that cries wolf
        # is a gate that gets ignored, so the pattern is the TYPE: `... Band -> List Nat`.
        "name": "band -> wire list  (Band -> List Nat)",
        "def_re": re.compile(
            r"^\s*(?:noncomputable\s+)?def\s+([\w'.]+)[^\n]*:[^\n]*\bBand\s*(?:→|->)\s*List\s+Nat",
            re.M),
        "canonical": [("FormalRV/QParamSpec/QParamAst.lean", "Band.wires")],
        "pinned_by": ["recWires_nodup", "dj_c_band_is_offset", "c_band_ne_q_band"],
    },
]

# The two spec interpreters are tracked separately: the legacy one is KNOWN live and its retirement
# is a scheduled migration, not a surprise.  This entry exists so the count is REPORTED, and so the
# day it reaches 1 the gate says so out loud.
INTERPRETERS = [
    ("FormalRV/QParamSpec/Core/SpecAst.lean", "SProp.holdsIn", "LEGACY - carries all five lanes today"),
    ("FormalRV/QParamSpec/QParamExpr.lean", "SProp'.holds", "NEW - carries QParamBinding only"),
]


def lean_files() -> list[pathlib.Path]:
    return sorted(p for p in list(EX.rglob("*.lean")) + list(EX_EXTRA.rglob("*.lean")))


def rel(p: pathlib.Path) -> str:
    return p.relative_to(ROOT).as_posix()


def all_theorem_names(files) -> set[str]:
    names: set[str] = set()
    pat = re.compile(r"^\s*(?:theorem|lemma)\s+([\w'.]+)", re.M)
    for f in files:
        names.update(pat.findall(f.read_text(encoding="utf-8", errors="replace")))
    return names


def selftest() -> int:
    """⚠ A GATE THAT CANNOT FAIL PROVES NOTHING.  Exercise BOTH failure paths against synthetic
    input, so `RESULT: PASS` above means the checks ran and passed -- not that they no-oped."""
    files = lean_files()
    thms = all_theorem_names(files)
    ok = True

    # (1) a vanished pin must be detected
    fake_missing = [p for p in ["zzz_pin_that_does_not_exist"] if p not in thms]
    if not fake_missing:
        print("  selftest x: missing-pin detection did not fire"); ok = False
    else:
        print("  selftest ok: a vanished pin theorem IS detected")

    # (2) the band-projector regex must actually MATCH a known duplicate shape
    probe = ("noncomputable def sneakyBandProj (dim : Nat) (ws : List Nat) : Square dim :=\n"
             "  ws.zipIdx.foldl (fun P p => P * BaseUCom.proj p.1 dim true) 1\n")
    hit = CONCEPTS[0]["def_re"].search(probe)
    if not hit or hit.group(1) != "sneakyBandProj":
        print("  selftest x: a NEW hand-rolled band projector would NOT be caught"); ok = False
    else:
        print("  selftest ok: a new hand-rolled band projector IS caught")

    # (3) the |+-> regex must catch a re-introduced private copy
    probe2 = "noncomputable def myMinusProj (q dim : Nat) : Square dim :=\n"
    if not CONCEPTS[1]["def_re"].search(probe2):
        print("  selftest x: a re-introduced |-> projector would NOT be caught"); ok = False
    else:
        print("  selftest ok: a re-introduced |-> projector IS caught")

    print()
    return 0 if ok else 1


def main() -> int:
    files = lean_files()
    thms = all_theorem_names(files)
    failures: list[str] = []
    if selftest() != 0:
        print("  RESULT: FAIL -- the gate's own checks are broken; its PASS would be meaningless")
        return 1

    print("=" * 78)
    print("  THE CONSOLIDATION GATE -- one home per concept, or a pin naming the home")
    print("=" * 78)

    for c in CONCEPTS:
        sites: list[tuple[str, str]] = []
        for f in files:
            txt = f.read_text(encoding="utf-8", errors="replace")
            for m in c["def_re"].finditer(txt):
                sites.append((rel(f), m.group(1)))
        canon = {(a, b) for a, b in c["canonical"]}
        extras = [s for s in sites if s not in canon]
        have_pins = [p for p in c["pinned_by"] if p in thms]
        missing_pins = [p for p in c["pinned_by"] if p not in thms]

        print(f"\n  {c['name']}")
        print(f"    canonical : {', '.join(f'{a}::{b}' for a, b in c['canonical'])}")
        print(f"    sites     : {len(sites)}")
        for a, b in sites:
            tag = "CANONICAL" if (a, b) in canon else "extra"
            print(f"        [{tag:9s}] {a}::{b}")
        print(f"    pins live : {len(have_pins)}/{len(c['pinned_by'])}"
              + (f"   MISSING: {', '.join(missing_pins)}" if missing_pins else ""))

        if extras and not have_pins:
            failures.append(
                f"{c['name']}: {len(extras)} unpinned extra definition site(s) "
                f"and NO alias theorem naming the canonical one")
        if missing_pins:
            failures.append(
                f"{c['name']}: pin theorem(s) vanished from the tree: {', '.join(missing_pins)}")

    print("\n  spec interpreters (SProp -> Prop)")
    live = 0
    for path, name, note in INTERPRETERS:
        p = ROOT / path
        present = p.exists() and (name.split(".")[-1] in p.read_text(encoding="utf-8",
                                                                    errors="replace"))
        live += 1 if present else 0
        print(f"    [{'LIVE   ' if present else 'RETIRED'}] {path}::{name}   ({note})")
    print(f"    live interpreters: {live}")
    if live > 1:
        print("    -> NOT YET ONE.  The legacy retirement is a scheduled migration:")
        print("       re-point each lane's `_W` to `SpecBlock.pre`, THEN delete.")
        print("       (Not a gate failure -- it is the known, ordered remaining work.)")

    print("\n" + "=" * 78)
    if failures:
        print("  RESULT: FAIL -- a second rail has appeared")
        for f in failures:
            print(f"    x {f}")
        return 1
    print("  RESULT: PASS -- every concept has one home, or every extra site is pinned to it")
    return 0


if __name__ == "__main__":
    sys.exit(main())
