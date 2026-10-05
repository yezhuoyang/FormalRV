#!/usr/bin/env python3
"""check_arith_prog_pairing.py — EVERY `PORT` ROW GETS A GADGET, EVERY PORT GADGET GETS A ROW.

  ★ WHY THIS EXISTS.  `PLAN_ARITHMETIC_PORT.md` §S0 partitions the 237 circuit-valued defs under
  `FormalRV/Arithmetic/` into four lists.  The `PORT` list is a COMMITMENT: each such def owes a
  `.prog` gadget and a state spec.  Without a check, a def silently drops out of the port (nobody
  notices a row that was never written) or a gadget appears with no ledger row behind it (nobody
  notices a circuit that corresponds to nothing in the prior design).

  ★ THE TWO DIRECTIONS, and they fail for different reasons.
    A. a `PORT` ledger row with no gadget  — work PROMISED and not done.  Counted, compared to the
       recorded baseline, and allowed to shrink but never grow.
    B. a gadget in a PORT `.prog` with no ledger row — a circuit that no prior-design def backs.
       This is an ERROR from the first commit: it means the gadget was invented rather than ported,
       and `TRANSPLANT.md`'s whole economy ("the row quotes and proves no arithmetic") does not
       apply to it.

  ⚠⚠ THE DESIGN CORPUS IS EXEMPT FROM DIRECTION B, AND THAT EXEMPTION IS THE WHOLE RISK HERE.
  `primer` … `Gidney2025` predate the port and describe published designs, not
  `FormalRV/Arithmetic/` defs; checking them in direction B would report ~110 false errors and the
  check would be turned off.  ⚠ So `PORT_PROGS` below is a HARDCODED LIST, and
  `renames-silently-disable-check-scripts` applies to it verbatim: **a new port `.prog` that is not
  added here is silently unchecked.**  Read the COUNTS this script prints, never its verdict alone.

  ⚠ Pairing is by NORMALISED name (`cuccaro_maj_chain` <-> `majChain`: lowercase, non-alphanumerics
  dropped).  A pair whose names do not normalise together must be written into `PAIR` explicitly —
  the same discipline as `survey_basis_rows.py`'s `ALIAS`, and for the same reason: a fuzzy matcher
  that INFLATES the paired column is worse than no matcher.

  usage:  python scripts/checks/check_arith_prog_pairing.py
"""
import io, os, re, sys, collections
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import read_program

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PROGS = os.path.join(ROOT, "FormalRV", "QParamSpec", "QParam")
LEDGER = os.path.join(PROGS, "ARITH_PORT_LEDGER.tsv")

# ⚠ HARDCODED — a new port `.prog` not listed here is NOT CHECKED.  See the header.
PORT_PROGS = ["80_Cuccaro.prog", "81_RippleCarry.prog", "82_ModularAdder.prog",
              "83_ModMult.prog", "05_cells.prog", "15_chains.prog"]

# explicit pairs whose names do not normalise together.  Written here and nowhere else.
PAIR = {}

# ⚠ the unpaired `PORT` count on the commit that introduced this script — the whole port is
#   outstanding.  It may only go DOWN.
BASELINE_UNPAIRED = 178

DECL = re.compile(r'^(gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\[')


def norm(s):
    return re.sub(r'[^a-z0-9]', '', s.lower())


def main():
    if not os.path.exists(LEDGER):
        print("FAIL: %s does not exist — run scripts/generators/build_arith_ledger.py"
              % os.path.relpath(LEDGER, ROOT))
        return 1
    rows = [l.rstrip('\n').split('\t')
            for l in io.open(LEDGER, encoding='utf-8').read().split('\n') if l.strip()][1:]
    lists = collections.Counter(r[3] for r in rows)
    port = [r for r in rows if r[3] == "PORT"]

    present = [f for f in PORT_PROGS if os.path.exists(os.path.join(PROGS, f))]
    missing = [f for f in PORT_PROGS if f not in present]

    gadgets = {}
    for f in present:
        for i, ln in enumerate(read_program(os.path.join(PROGS, f)).split('\n')):
            m = DECL.match(ln)
            if m and m.group(1) == 'gadget':
                gadgets[m.group(2)] = "%s:%d" % (f, i + 1)

    gnorm = {norm(g): g for g in gadgets}
    paired, unpaired = [], []
    for r in port:
        key = norm(PAIR.get(r[0], r[0]))
        (paired if key in gnorm else unpaired).append(r)

    ledger_norm = {norm(PAIR.get(r[0], r[0])) for r in rows}
    orphan = [(g, loc) for g, loc in gadgets.items() if norm(g) not in ledger_norm]

    print("check_arith_prog_pairing")
    print("  ledger: %d rows  (PORT %d, RESOURCE-ONLY %d, EXCLUDED-BY-RULE %d, ALREADY-CARRIED %d)"
          % (len(rows), lists.get("PORT", 0), lists.get("RESOURCE-ONLY", 0),
             lists.get("EXCLUDED-BY-RULE", 0), lists.get("ALREADY-CARRIED", 0)))
    print("  port .prog files present: %d of %d  %s"
          % (len(present), len(PORT_PROGS), present or "(none yet)"))
    if missing:
        print("    not yet created: %s" % ', '.join(missing))
    print("  gadgets in port .prog files: %d" % len(gadgets))
    print()
    print("  A. PORT rows PAIRED with a gadget : %d" % len(paired))
    print("  A. PORT rows with NO gadget       : %d   (baseline %d)"
          % (len(unpaired), BASELINE_UNPAIRED))
    print("  B. port gadgets with NO ledger row: %d" % len(orphan))
    for g, loc in sorted(orphan):
        print("        %-32s %s" % (g, loc))
    print()

    rc = 0
    if len(unpaired) > BASELINE_UNPAIRED:
        print("FAIL (A): %d unpaired PORT rows, ABOVE the baseline of %d — the ledger grew without "
              "the gadgets" % (len(unpaired), BASELINE_UNPAIRED))
        rc = 1
    if orphan:
        print("FAIL (B): a port gadget has no ledger row — it was invented, not ported.  Either "
              "add its `FormalRV/Arithmetic/` source to the ledger or record a REFUSALS.md entry.")
        rc = 1
    if rc == 0:
        if not unpaired:
            print("PASS: every PORT row has a gadget and every port gadget has a row.")
        else:
            print("BASELINE: %d of %d PORT rows still owe a gadget — at or below the recorded "
                  "baseline.  Not a pass; S4-S8 are the stages that drive it to 0."
                  % (len(unpaired), len(port)))
    return rc


if __name__ == "__main__":
    sys.exit(main())
