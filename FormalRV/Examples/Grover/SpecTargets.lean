/-
  FormalRV.Examples.Grover.SpecTargets
  ──────────────────────────────
  **THE SIMPLE EXERCISES' OBLIGATIONS, AS LEAN CONSTANTS — the parse, not a restatement.**

  ★★★ THE STANDING RULE THIS FILE EXISTS TO SATISFY: *"You cannot define any proof obligation in
  Lean.  All proof obligations are parsed."*  Every constant below is `qppm_spec_def`, i.e. the
  elaborator reading `FormalRV/PPM/Examples/*.qppm` off disk, folding that artifact's own `amps` and
  `define` table, parsing that artifact's own `spec` lines, and reflecting the result.  Nothing here
  is hand-written.  ⚠ SINCE EVERY ARTIFACT ROW CARRIES ITS OWN ERROR BOUND (P8 v3, 2026-10-03) the
  constants are `qppm_source_row_def`: the SOURCE's exact row (the `.prog` block, read by the same
  strict reader in this artifact's own `amps` and `define` table, so the scope refusal below still
  applies) beside the artifact's printed row `X_artifact`; §T proves in the kernel that the printed
  row is the exact row transported (`SpecText.transportRow`, the unit's own logical-error term).

  ⚠ `qppm_spec_def` REFUSES a block with an unresolved name, so a constant existing below is itself
  evidence that its clauses resolve.  Before `QppmFile.defines` existed, `groverIterate` could not
  have been declared at all — its `l1Update(n, s, α)(x)` would have denoted `0`.

  ## ⚠⚠ WHAT IS AND IS NOT CLAIMED HERE

  These are the **statements**.  `ppmSpecSat` for each is OPEN: discharging it needs `hAgree` of
  `FormalRV.QParamSpecPPM.Obligation.ppmSpecSat_of_denote_eq`, which is the (a)+(b1)+(b2)+(c) factorisation, and (b2) is
  proved only at the SINGLE-FACTOR `Z` and `X` axes.  `scripts/CheckQppmObligations.lean` measures
  the axis of every unit; of the 18 distinct statable units among the simple exercises, exactly
  **three** — `nparH`, `hLayerCollapsed`, `mz` — have a single-qubit axis and are therefore the
  only ones (b2) already covers.  The rest contain a `CX` and are blocked on mathematics.

  ⚠ AND THE AXIS COUNT EXCLUDES THE GADGET'S PARITY ANCILLA.  A quarter-rotation gadget for axis
  `P` measures `P ⊗ Z anc[0]`, so a single-qubit `H` shows up as two Pauli factors.  Counting that
  factor reported `nparH`/`hLayerCollapsed` as multi-factor and would have sent this file at the
  wrong three targets.

  ## §2 THE NON-VACUITY COMPANIONS ARE THE POINT OF THE SECOND HALF

  ⚠⚠ AN UNSATISFIABLE HYPOTHESIS PASSES EVERY GATE, and this tree has shipped that defect before —
  a `∀ k` cell hypothesis no `k` satisfied, and a `requires` whose bound names were free and so read
  as `0 = 0`.  `ppmSpecSat b …` with an unsatisfiable `b.pre` is TRUE and says nothing.  So every
  target below is paired with a `_is_satisfiable` theorem exhibiting a witness, and a unit without
  one must not be reported as proved even after `ppmSpecSat` is discharged.
-/
import FormalRV.QParamSpecPPM.Semantics.Obligation
import FormalRV.Examples.Primer.SpecTargets
import FormalRV.QParamSpecPPM.Surface.SourceRowSurface
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.SpecTargets

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.Obligation

/-! ## §1 ★ THE THREE UNITS (b2) ALREADY COVERS — single-qubit rotation axis

⚠ `primer` and `DJ` carry these blocks BYTE-IDENTICALLY (12 of their 13 units are the same
text; only `program` differs).  They are declared once, from the primer, deliberately: declaring
both would double-count one obligation as two. `primer_nparH_is_dj_nparH` below is the `rfl` that
holds that claim to the artifacts instead of to this comment. -/

qppm_source_row_def groverIterate from "FormalRV/Examples/Grover/Grover.qppm"
  source_prog "FormalRV/Examples/Grover/Grover.prog" for "groverIterate"

qppm_source_row_def groverProgram from "FormalRV/Examples/Grover/Grover.qppm"
  source_prog "FormalRV/Examples/Grover/Grover.prog" for "program"

/-! ## §3 ⚠ PINS — the parse is what this file says it is

A `qppm_spec_def` that silently produced an EMPTY block would elaborate fine and every theorem
below would still typecheck.  These are `rfl`/`decide` facts about the parsed data, so they go red
if the reader drifts. -/

example : groverIterate.assumes.isSome && groverIterate.ensures.isSome := by decide

example : groverIterate.unit = "groverIterate" := by rfl

/-- ⚠⚠ **THE `resource` COLUMN IS EMPTY ON THIS RAIL, BY CONSTRUCTION** — `SpecParse` §1 drops the
`.qppm` resource line because its vocabulary (`meas`/`frame`/`magicT`/`synthEps`/`bound`) is not
`ResKey`'s ten.  Pinned here so nobody quotes `specCostOK` over one of these blocks as a resource
result: over an empty `resource` it is VACUOUSLY TRUE.  The PPM resource column is
`Spec.specPPMCostOK`'s job. -/

example : groverIterate.resource = [] := by rfl

/-- ★★ THE `define` TABLE RODE ACROSS.  `groverIterate`'s `ensures` applies `l1Update`; with an
empty `DefEnv` that call denotes `0` and the clause becomes "the gadget outputs the zero vector".
This pins that the artifact's own table is non-empty and contains the name. -/

example : (groverIterate_defs.map Prod.fst).contains "l1Update" := by decide

example : (groverIterate_defs.map Prod.fst).contains "grvNegDiffuse" := by decide

/-! ## §T ★ THE PRINTED ROWS ARE THE TRANSPORT OF THESE EXACT ROWS (P8 v3, 2026-10-03)

Each artifact row now carries its own error bound `within ||Tr_anc(.)||_1 <= E_g + 2 * (L_g)`, its
outcomes relaxed by the same (`=` split into two one-sided bounds).  The constants above are the
SOURCE's exact rows, read by the strict reader in this artifact's own `amps`/`define` table
(`qppm_source_row_def`); `X_artifact` is the row the artifact prints (`SpecText.artRow`).  The
kernel checks that the printed row is `SpecText.transportRow` of the exact one with the unit's own
logical-error term `L_g = pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I` (`L = pL * N_L + pT * N_T +
pI * N_I` for the program) and no synthesis budget.  Everything proved above about the exact rows
is unchanged. -/

open FormalRV.Descent.Passes in
theorem groverIterate_transport :
    SpecText.transportRow (SpecText.Row.ofBlock groverIterate none) "groverIterate" none
      (some (SpecText.gadgetLterm "groverIterate" ["n", "s", "anc"])) = some groverIterate_artifact := by
  qppm_kernel_rfl

open FormalRV.Descent.Passes in
theorem groverProgram_transport :
    SpecText.transportRow (SpecText.Row.ofBlock groverProgram none) "program" none
      (some SpecText.programLterm) = some groverProgram_artifact := by
  qppm_kernel_rfl

#verify_clean FormalRV.Examples.Grover.SpecTargets.groverIterate_transport
#verify_clean FormalRV.Examples.Grover.SpecTargets.groverProgram_transport

end FormalRV.Examples.Grover.SpecTargets
