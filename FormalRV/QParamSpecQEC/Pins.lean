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
those lines in `allocd`/`ancTotal` to check the `anc:` header and emits NO `QECStmt` for them, so
`QECStmt.alloc` never appears in a parsed `.qec` program.  A file claiming `allocs: 0` would be
claiming nothing, which is why the emitter does NOT write that key. -/

#guard (costOf djBody).allocs == 0
#guard (costOf groverBody).allocs == 0

/-! ## §3. ★★ THE FILE'S OWN `resource` LINE IS SATISFIED — AND IT IS NOW **READ**, NOT TYPED.

⚠⚠ **THIS SECTION USED TO TRANSCRIBE.**  It read

    def djRes : List (String × Nat) := [("merges", 16), ("extracts", 46), …]

under a comment saying these were "the ones written in `10_DJ.qec`" — and nothing checked that they
were.  `Spec.parseResource` existed and had **zero callers**, so `10_DJ.qec:192`'s own
`resource { … }` line was read by nothing in the tree and a file declaring `merges: 999` would have
left this file green.  Both operands of the obligation now come from the same bytes. -/

qec_resource_def djRes from "FormalRV/QEC/Exercises/10_DJ.qec"

/-! ★ THE READ IS NOT EMPTY.  A `qec_resource_def` that silently produced `[]` would satisfy
`specQECCostOK` vacuously — the exact failure `resourceKeysPresent` exists to expose — so the keys
are pinned before the obligation is quoted. -/
#guard resourceKeysPresent djRes == ["merges", "extracts", "decodes", "magic"]

/-! ★★ AND IT IS THE FILE'S ACTUAL NUMBERS, positively identified.  Pinning only the KEY LIST would
pass on a reader that returned every key with the wrong value. -/
#guard djRes == [("merges", 16), ("extracts", 46), ("decodes", 46), ("magic", 0)]

#guard specQECCostOK djBody djRes == true

/-! ## §4. ⚠⚠ THE NEGATIVE CONTROLS — the checker really refuses.
One key perturbed at a time, and on more than one key, so the check is not merely looking at the
first. -/

#guard specQECCostOK djBody [("merges", 17)]   == false
#guard specQECCostOK djBody [("extracts", 45)] == false
#guard specQECCostOK djBody [("decodes", 47)]  == false
#guard specQECCostOK djBody [("magic", 1)]     == false

/-! ## §4b. ★★ THE `magic` COLUMN IS REAL NOW — it could only ever read 0 before.

`QECStmt.magic` existed and `QECCost.magic` counted it, and the `.qec` GRAMMAR had no production for
either — so every generated file declared `magic: 0` while its own header recorded the injections
its source needed.  `60_GE2021.qec` said 378 and wrote none.  A cost column that no surface syntax
can populate charges nothing, which is the exact failure `QECStmt.magic`'s docstring says that node
exists to prevent.

`QParamQEC/ParserProgram.lean` now reads `syscall magic |T> xn` / `syscall magic |CCZ> xn`, spelled
as `QECStmt.pretty` prints it. -/

qec_def measAdderBody from "FormalRV/QEC/Exercises/30_MeasAdder.qec"

#guard (costOf measAdderBody).magic == 21

/-! ★ AND IT IS THE PROGRAM'S OWN NUMBER: `30_MeasAdder.prog` lowers to 21 T/CCZ injections, its
`.qec` header says 21, its `syscall magic` lines number 21, and the `.sysprog` schedules 21
`request_magic` calls.  Four layers, one number, none of them transcribed from another. -/
#guard (costOf measAdderBody).magic == 21
#guard (costOf djBody).magic == 0
#guard (costOf groverBody).magic == 0

/-! ⚠⚠ THE NEGATIVE CONTROLS FOR THE NEW KEY.  A production whose column is never seen to REFUSE is
not known to check anything — and this column read 0 for its whole existence. -/
#guard specQECCostOK measAdderBody [("magic", 21)] == true
#guard specQECCostOK measAdderBody [("magic", 20)] == false
#guard specQECCostOK measAdderBody [("magic", 22)] == false
#guard specQECCostOK measAdderBody [("magic", 0)]  == false
#guard resourceKeysPresent [("merges", 63), ("magic", 21)] == ["merges", "magic"]

/-! ⚠ WHAT IS STILL MISSING, AND IT IS NOT THE DRAW.  The magic STATE is now requested; the joint
`Z̄⊗Z̄` MERGE that consumes it is not written, because `PPMStmt.useT q` names only `q` — the magic
patch has no index in that IR, so `Gidney21.stmtMeasurements` has no honest Pauli product to return
and `Gidney21.programUnrouted` counts every injection as UNROUTED.  Recorded here so the `magic: 21`
above is not read as "T teleportation is fully scheduled". -/

/-! ## §5. ⚠ THE VACUITY, NAMED.

A file writing NO `resource` line satisfies the obligation.  That is not a defect in the checker —
it is why `resourceKeysPresent` must be quoted beside it. -/

#guard specQECCostOK djBody [] == true
#guard resourceKeysPresent [] == []

end FormalRV.QParamSpecQEC

-- resource-binding control run 2026-08-24: perturbing 10_DJ.qec `merges: 16`->`17` (with a
-- content change here, per the staleness trap) breaks §3 at BOTH the identity guard and the
-- obligation, exit 1; restoring makes it green.  Before `qec_resource_def` the same perturbation
-- changed NOTHING, because the numbers were transcribed into this file by hand.
