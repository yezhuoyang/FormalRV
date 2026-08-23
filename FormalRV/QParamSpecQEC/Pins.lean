/-
  FormalRV.QParamSpecQEC.Pins
  ───────────────────────────
  **THE `.qec` RESOURCE OBLIGATION, RUN.**

  `QParamQEC` holds a file to its STRUCTURE.  `QParamSpecQEC` holds it to its COST: every key a
  `.qec` file writes in `resource { … }` must equal what the parsed program COUNTS.

  ⚠ Each check is paired with `resourceKeysPresent`.  `specQECCostOK` is a conjunction over the keys
  a file WRITES, so a file writing none passes trivially — the pairing is what separates "checked"
  from "claimed nothing".

  ⚠⚠ AND THE NEGATIVE CONTROLS ARE RUN, NOT ASSERTED.  A checker never seen to REFUSE is not known
  to check anything.

  ★ THIS LAYER ALREADY CAUGHT A REAL ERROR.  The emitter first computed its `resource` line from its
  OWN bookkeeping — and was wrong on two keys (`merges` off by one on Grover, and `allocs` claimed
  16 where the parse yields 0).  It now derives the line by parsing its own output and reading
  `costOf` off the statements, so the claim and the program are the same object by construction.
-/
import FormalRV.QParamSpecQEC.Spec
import FormalRV.QParamSpec.Core.SourceLoad

namespace FormalRV.QParamSpecQEC

open FormalRV.QEC.Kernel FormalRV.QParamQEC

set_option maxRecDepth 100000

qec_def djBody     from "FormalRV/QEC/Exercises/10_DJ.qec"
qec_def groverBody from "FormalRV/QEC/Exercises/20_Grover.qec"

/-! ## §1. The counted cost of the generated corpus.

⚠ `#guard`, not `rfl`: these are long lists and the kernel need not reduce them.
⚠⚠ I GUESSED THESE FIRST AND WAS WRONG — measure, then write the number down. -/

#guard costOf djBody     == ⟨16, 46, 46, 0, 0⟩
#guard costOf groverBody == ⟨18, 44, 44, 0, 0⟩

/-! ## §2. ⚠⚠ `allocs` IS REFUSAL-SATISFIABLE ON EVERY `.qec` FILE — pinned as a WARNING.

`10_DJ.qec` writes SIXTEEN `alloc anc[lo,hi)` lines, and the count is ZERO.  The parser records
those lines in `allocd`/`ancTotal` to check the `anc:` header and emits NO `KStmt` for them, so
`KStmt.alloc` never appears in a parsed `.qec` program.  A file claiming `allocs: 0` would be
claiming nothing, which is why the emitter does NOT write that key. -/

#guard (costOf djBody).allocs == 0
#guard (costOf groverBody).allocs == 0

/-! ## §3. ★★ THE FILE'S OWN `resource` LINE IS SATISFIED.

The declared numbers below are the ones written in `10_DJ.qec`, which the emitter derived by
parsing that very file. -/

def djRes : List (String × Nat) :=
  [("merges", 16), ("extracts", 46), ("decodes", 46), ("magic", 0)]

#guard specQECCostOK djBody djRes == true
#guard resourceKeysPresent djRes == ["merges", "extracts", "decodes", "magic"]

/-! ## §4. ⚠⚠ THE NEGATIVE CONTROLS — the checker really refuses.
One key perturbed at a time, and on more than one key, so the check is not merely looking at the
first. -/

#guard specQECCostOK djBody [("merges", 17)]   == false
#guard specQECCostOK djBody [("extracts", 45)] == false
#guard specQECCostOK djBody [("decodes", 47)]  == false
#guard specQECCostOK djBody [("magic", 1)]     == false

/-! ## §5. ⚠ THE VACUITY, NAMED.

A file writing NO `resource` line satisfies the obligation.  That is not a defect in the checker —
it is why `resourceKeysPresent` must be quoted beside it. -/

#guard specQECCostOK djBody [] == true
#guard resourceKeysPresent [] == []

end FormalRV.QParamSpecQEC
