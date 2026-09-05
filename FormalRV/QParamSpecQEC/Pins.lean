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

  ## ⚠⚠ THE SUBJECT CHANGED, AND THE REASON MATTERS

  This file used to bind `FormalRV/QEC/Exercises/{10_DJ,20_Grover,30_MeasAdder}.qec`.  Those six
  GENERATED artifacts — 18,956 unrolled lines — are **deleted**, and with them
  `Exercises/Corpus.lean`, which existed only to bind them.  Three measured reasons:

  * **Their emitter cannot run.**  `scripts/EmitQecExercises.lean:47` reads
    `FormalRV/QParamSpec/QParam/{nm}.prog`; that directory now holds only `.md`/`.tsv` — the corpus
    moved to `FormalRV/QParamSpec/Basis/<Paper>/`.  They were the output of a script that no
    longer resolves its own inputs.
  * **Their stated provenance was false.**  `Corpus.lean`'s header said they came *"down the whole
    chain … `Gidney21.compileToQEC` at d = 27"*.  The emitter does not import `EndToEnd`; every
    occurrence of `compileToQEC` in it is inside a string literal or a docstring.
  * **They are the wrong KIND of artifact.**  A `.qec` is written and PARSED, never rendered out of
    a Lean term.  A flat 11,082-line file at one toy parameter point is precisely what the
    parametric surface exists to replace.

  ⇒ The obligation is re-homed onto `FormalRV/Examples/QECLanguage/09_cnot_surface_d3.qec`, which is
  HAND-WRITTEN.  A `resource` line was added to it for exactly this purpose.
-/
import FormalRV.QParamSpecQEC.Spec
import FormalRV.QParamSpec.Core.SourceLoad

namespace FormalRV.QParamSpecQEC

open FormalRV.QEC.Kernel FormalRV.QParamQEC

qec_def cnotBody from "FormalRV/Examples/QECLanguage/09_cnot_surface_d3.qec"

/-! ## §1. ★★ THE FILE'S OWN `resource` LINE IS READ, NOT TYPED.

⚠⚠ **THIS SECTION USED TO TRANSCRIBE.**  It read

    def djRes : List (String × Nat) := [("merges", 16), ("extracts", 46), …]

under a comment saying these were "the ones written in `10_DJ.qec`" — and nothing checked that they
were.  `Spec.parseResource` existed and had **zero callers**, so the file's own `resource { … }`
line was read by nothing in the tree and a file declaring `merges: 999` would have stayed green.
`qec_resource_def` binds the claim AS the parse, so both operands come from the same bytes. -/

qec_resource_def cnotRes from "FormalRV/Examples/QECLanguage/09_cnot_surface_d3.qec"

/-! ★ THE READ IS NOT EMPTY.  A `qec_resource_def` that silently produced `[]` would satisfy
`specQECCostOK` vacuously — the exact failure `resourceKeysPresent` exists to expose — so the keys
are pinned BEFORE the obligation is quoted. -/
#guard resourceKeysPresent cnotRes == ["merges", "extracts", "decodes", "magic"]

/-! ★★ AND IT IS THE FILE'S ACTUAL NUMBERS.  Pinning only the KEY LIST would pass on a reader that
returned every key with the wrong value. -/
#guard cnotRes == [("merges", 2), ("extracts", 3), ("decodes", 3), ("magic", 0)]

/-! ## §2. The counted cost, and the obligation.

★ Horsman's CNOT is two seams plus a destructive read: `merge/extract/split/decode` twice, then a
single-patch `extract/decode`.  Ten statements — so 2 merges, 3 extractions, 3 decodes. -/

#guard costOf cnotBody == ⟨2, 2, 3, 3, 0, 0⟩
#guard specQECCostOK cnotBody cnotRes == true

/-! ★★ **`merges` AND `ppms` AGREE ON EVERY BATCH-FREE FILE**, and that is the property that makes
the new column safe to add: `09` has no `mergeBatch`, so the second number is the first.  A batch is
the ONLY statement where they differ, and that difference IS the high-rate-surgery speedup.
⚠ A file that declares neither still passes vacuously — `resourceKeysPresent` above is the guard. -/
#guard (costOf cnotBody).merges == (costOf cnotBody).ppms

/-! ★★★ AND THE BATCH SEPARATES THEM.  ONE seam, THREE products.  ⚠ Before this arm was corrected
it read `⟨tgts.length, …⟩` in `merges` — the opposite doctrine from `Kernel.Resource.stmtMerges`,
which `QParamQEC.File.checkClaims` uses, so one file would have needed two different `merges:`. -/
private def bt3 : LTarget := [⟨.lit 0, .lit 0, FormalRV.PPM.Prog.PKind.z⟩]
#guard (costOf [QECStmt.mergeBatch [bt3, bt3, bt3]]).merges == 1
#guard (costOf [QECStmt.mergeBatch [bt3, bt3, bt3]]).ppms   == 3

/-! ⚠ AND THIS RAIL DOES NOT ADVERTISE A KEY IT CANNOT CHECK — `ppmrank` is env-relative and
`costOf` has no env, so it is `File.checkClaims`'s column only. -/
#guard resourceKeysPresent [("ppms", 3)]    == ["ppms"]
#guard resourceKeysPresent [("ppmrank", 3)] == []
#guard specQECCostOK [QECStmt.mergeBatch [bt3, bt3, bt3]] [("merges", 3)] == false
#guard specQECCostOK [QECStmt.mergeBatch [bt3, bt3, bt3]] [("ppms", 3)]   == true

/-! ## §3. ⚠⚠ THE NEGATIVE CONTROLS — the checker really refuses.
One key perturbed at a time, and on more than one key, so the check is not merely looking at the
first. -/

#guard specQECCostOK cnotBody [("merges", 3)]   == false
#guard specQECCostOK cnotBody [("extracts", 2)] == false
#guard specQECCostOK cnotBody [("decodes", 4)]  == false
#guard specQECCostOK cnotBody [("magic", 1)]    == false

/-! ## §4. ⚠⚠ `allocs` IS REFUSAL-SATISFIABLE ON EVERY `.qec` FILE — pinned as a WARNING.

`09` writes TWO `alloc anc[lo,hi)` lines and the count is ZERO.  The flat parser records those lines
in `allocd`/`ancTotal` to check the `anc:` header and emits NO `QECStmt` for them, so
`QECStmt.alloc` never appears in a parsed `.qec` program.

★ THIS IS THE DEFECT THE SCOPED `alloc anc[lo,hi):` PRODUCTION EXISTS TO CLOSE — see
`FormalRV/Examples/QECLanguage/12_loop_seam.qec`.  Until the parametric reader lands the column stays dead,
and no file may quote `allocs` as evidence. -/

#guard (costOf cnotBody).allocs == 0

/-! ## §5. ⚠ THE VACUITY, NAMED.

A file writing NO `resource` line satisfies the obligation.  That is not a defect in the checker —
it is why `resourceKeysPresent` must be quoted beside it.  ⚠ Examples 01–08 carry no `resource`
block at all, so all eight satisfy `specQECCostOK` vacuously; `09` is the only one held to a claim,
which is why the `resource` line was added there rather than anywhere else. -/

#guard specQECCostOK cnotBody [] == true
#guard resourceKeysPresent [] == []

end FormalRV.QParamSpecQEC

-- resource-binding control run 2026-08-24: perturbing 09_cnot_surface_d3.qec `merges: 2`->`3`
-- (with a content change here, per the staleness trap) breaks §1's identity guard AND §2's
-- obligation, exit 1; restoring makes it green.  Before `qec_resource_def` the same perturbation
-- changed NOTHING, because the numbers were transcribed into this file by hand.

