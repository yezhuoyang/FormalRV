#!/usr/bin/env python3
"""Every module under `FormalRV/System/` is either IN the audited closure or ON the ledger.

WHY THIS EXISTS
---------------
`docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` and `docs/design/SYSTEM_LAYER_DESIGN.md` describe an artifact built from six
modules.  The directory holds 67, and `lake build` builds nearly all of them.  The other 61 are not
merely unused — many re-model the SAME quantities the shipped VM computes, and at least three
CONTRADICT it:

  * `Magic/MagicStateReadiness.lean` proves a consumer that fires early "must WAIT";
    `ftq_vm/backend/causality.py` says finding the buffer empty "is a fault, not a wait".
  * `Decoder/DecoderBacklogModel.lean` models a clamped decoder backlog — the twin of the `_sim`
    recurrence deleted from `summary.py` for being unreachable.  One was deleted as dead; the
    other is still built.
  * `Decoder/ReactionLimitedRuntime.lean` carries a third reaction model beside `reaction.py`'s
    derived one and `resolve_extra`'s dependency one.

(2026-10-11: "the shipped VM" and "the shipped engine" here and in the ledger are the Python backend
`ftq_vm/backend/`, deleted on that day by owner decision; `causality.py`, `summary.py` and `reaction.py`
were its modules, last present at commit 929effbe.  The contradictions are recorded as they stood.
The rule below does not depend on the backend: it classifies Lean modules.)

A reader who lands on the wrong file gets a number the shipped engine does not agree with, and
nothing tells them which is authoritative.  The repo already applies the rule "two models of one
quantity is how the 894x decoder confusion happened" to the Python side; this applies it to Lean.

WHAT IT ENFORCES
----------------
A module outside the audited closure must appear in `scripts/checks/system_ledger.tsv` with a STATUS.
That is the whole rule: no module may be silently present.  It does NOT require the debt to be
zero — it requires the debt to be COUNTED, so it cannot grow unnoticed.

  AUDITED      ⚠ NOT A WRITABLE STATUS — it is the name for "in the closure", and such a module
               must NOT be on the ledger.  Writing it in the TSV yields `BAD STATUS`, because it
               is deliberately absent from `VALID` below.
  SUPERSEDED   an older model of a quantity the shipped artifact computes elsewhere; names its
               replacement, so a reader who lands here is redirected rather than misled
  EXPLORATORY  a model of something the shipped artifact does not compute at all; no conflict
  SUPPORT      infrastructure with no quantity of its own (examples, params, plumbing)
  JUSTIFIES    a model whose THEOREM backs a simplification the shipped artifact relies on — it
               agrees with the shipped quantity rather than rivalling it, which is what separates
               it from SUPERSEDED.  ⚠ In `VALID` and advertised in the TSV header, but used by
               ZERO rows; whoever added the constant never filed anything under it.
  UNCLASSIFIED  ⚠ DEBT.  Nobody has decided.  Counted and reported; drive it to zero.

Exit 1 if a module is missing from the ledger, if the ledger names a module that no longer exists,
or if a module is both audited and laddered.  ⚠ Self-tests its own rule first, so a pass means
teeth rather than silence.
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
SYS = ROOT / "FormalRV" / "System"
LEDGER = ROOT / "scripts" / "checks" / "system_ledger.tsv"

#: The modules the two documents describe as the artifact.  Everything reachable from these by
#: `import` is audited; everything else must be on the ledger.
AUDITED_ROOTS = [
    "FormalRV.System.SysProg",
    "FormalRV.System.Schedule",
    "FormalRV.System.Compile",
    "FormalRV.System.Machine",
    "FormalRV.System.VM",
]

VALID = {"SUPERSEDED", "EXPLORATORY", "SUPPORT", "JUSTIFIES", "UNCLASSIFIED"}


def module_name(p: pathlib.Path) -> str:
    rel = p.relative_to(SYS).as_posix()[:-5]
    return "FormalRV.System." + rel.replace("/", ".")


def scan() -> dict:
    return {module_name(f): set(re.findall(r"^import\s+(\S+)", f.read_text(encoding="utf-8"), re.M))
            for f in SYS.rglob("*.lean")}


def closure(mods: dict, roots: list) -> set:
    seen, stack = set(), [r for r in roots if r in mods]
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(i for i in mods.get(m, ()) if i in mods)
    return seen


def read_ledger() -> dict:
    if not LEDGER.exists():
        return {}
    out = {}
    for line in LEDGER.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split("\t")
        out[parts[0]] = (parts[1] if len(parts) > 1 else "", "\t".join(parts[2:]))
    return out


def _self_test() -> list:
    """⚠ THE CHECK MUST FAIL ON A KNOWN-BAD INPUT, or a pass means nothing."""
    fake_mods = {"A": {"B"}, "B": set(), "C": set()}
    reach = closure(fake_mods, ["A"])
    bad = []
    if reach != {"A", "B"}:
        bad.append(f"self-test: closure({{A->B}}, [A]) = {reach}, expected {{A, B}}")
    if "C" in reach:
        bad.append("self-test: closure reached an unimported module")
    return bad


def main() -> int:
    problems = _self_test()
    if problems:
        for p in problems:
            print(f"  SELF-TEST FAILED: {p}")
        return 1

    mods = scan()
    audited = closure(mods, AUDITED_ROOTS)
    outside = set(mods) - audited
    ledger = read_ledger()

    missing = sorted(outside - set(ledger))
    stale = sorted(set(ledger) - set(mods))
    both = sorted(set(ledger) & audited)
    badstat = sorted(m for m, (s, _r) in ledger.items() if s not in VALID)

    for m in missing:
        print(f"  MISSING FROM LEDGER  {m}")
        print("      a module under System/ is neither audited nor accounted for; add a row to "
              "scripts/checks/system_ledger.tsv")
    for m in stale:
        print(f"  STALE LEDGER ROW     {m}  (no such module — delete the row)")
    for m in both:
        print(f"  BOTH                 {m}  (in the audited closure AND on the ledger)")
    for m in badstat:
        print(f"  BAD STATUS           {m}  ({ledger[m][0]!r} not in {sorted(VALID)})")

    counts: dict = {}
    for _m, (s, _r) in ledger.items():
        counts[s] = counts.get(s, 0) + 1
    print(f"\n  {len(mods)} modules under FormalRV/System/")
    print(f"    audited closure   {len(audited)}  (roots: {', '.join(r.split('.')[-1] for r in AUDITED_ROOTS)})")
    print(f"    on the ledger     {len(ledger)}")
    for s in sorted(counts):
        mark = "  <- DEBT, drive to zero" if s == "UNCLASSIFIED" else ""
        print(f"      {s:13s} {counts[s]:3d}{mark}")

    if missing or stale or both or badstat:
        print("\nsystem-ledger check FAILED")
        return 1
    print("\nsystem-ledger check OK (every module is audited or accounted for)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
