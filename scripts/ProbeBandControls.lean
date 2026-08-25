/-  scripts/ProbeBandControls.lean — NEGATIVE + POSITIVE controls for the BAND ALGEBRA (d9d4ff5e).
    ⚠ My first attempt at these was VACUOUS: both controls were refused for a SYNTAX error and
    never reached clause (1b) at all.  A control refused for the wrong reason proves nothing. -/
import FormalRV.QParamSpec.Parser
open Exercise.Parser

/-- N1 — a genuinely DEAD read.  `c[cb]` is read by a `when` and nothing ever writes it.
    Clause (1b) `slotReadBeforeWrite` MUST still refuse this. -/
def deadRead : String :=
"params n

map id()(i) = i

gadget deadReadCtl[q: 1, c: cb+1](cb):
  when c[cb]:
    X(0)

program drp[q: n, c: 1]:
  deadReadCtl(0) @ id()
"

/-- N2 — an OUT-OF-ORDER write: slot `cb+1` written before slot `cb`.
    Clause (1c) `slotOutOfOrder` MUST still refuse this. -/
def outOfOrder : String :=
"params n

map id()(i) = i

gadget oooCtl[q: 2, c: cb+2](cb):
  measure 0 ↦ c[cb+1]
  measure 1 ↦ c[cb]

program oop[q: n, c: 2]:
  oooCtl(0) @ id()
"

/-- P1 — the SHAPE THE ALGEBRA EXISTS TO ADMIT: a callee writes the band, the caller reads it.
    Before `d9d4ff5e` this was REFUSED (the write was invisible through the `.call`).
    It MUST now be ACCEPTED — that is the whole claim. -/
def feedForward : String :=
"params n

map id()(i) = i

gadget prod[q: 1, c: cb+1](cb):
  H(0)
  measure 0 ↦ c[cb]

gadget cons[q: 2, c: cb+1](cb):
  prod(cb) @ id()
  when c[cb]:
    X(1)

program ffp[q: n, c: 1]:
  cons(0) @ id()
"

/-- P2 — THE GIDNEY SHAPE: the band is written INSIDE a `when` and read OUTSIDE it.
    This is the shape `70_Gidney2025.prog` was refused for, and it is CORRECT: records start at 0,
    so on the untaken branch the band is unwritten and the consumer `when` is simply false. -/
def condWriteUncondRead : String :=
"params n

map id()(i) = i

gadget prod2[q: 1, c: cb+1](cb):
  H(0)
  measure 0 ↦ c[cb]

gadget gated[q: 3, c: cb+2](cb):
  measure 0 ↦ c[cb]
  when c[cb]:
    prod2(cb+1) @ id()
  when c[cb+1]:
    X(2)

program cwp[q: n, c: 2]:
  gated(0) @ id()
"

def main : IO Unit := do
  IO.println "══ NEGATIVE — these MUST be REFUSED, and for the RIGHT clause ══"
  for (nm, src) in [("N1 dead read", deadRead), ("N2 out-of-order write", outOfOrder)] do
    match parseChecked src with
    | .ok _     => IO.println s!"  ⚠⚠ DETECTOR BLIND — {nm} was ACCEPTED"
    | .error e  => IO.println s!"  refused ({nm}): {e}"
  IO.println ""
  IO.println "══ POSITIVE — these MUST be ACCEPTED (the algebra's whole purpose) ══"
  for (nm, src) in [("P1 callee writes / caller reads", feedForward),
                    ("P2 conditional write / unconditional read", condWriteUncondRead)] do
    match parseChecked src with
    | .ok f     => IO.println s!"  ACCEPTED ({nm}): {f.gadgets.length} gadgets"
    | .error e  => IO.println s!"  ⚠⚠ STILL REFUSED — {nm}: {e}"
