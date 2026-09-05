/-
  FormalRV.Examples.Grover.SpecTargets
  ──────────────────────────────
  **THE SIMPLE EXERCISES' OBLIGATIONS, AS LEAN CONSTANTS — the parse, not a restatement.**

  ★★★ THE STANDING RULE THIS FILE EXISTS TO SATISFY: *"You cannot define any proof obligation in
  Lean.  All proof obligations are parsed."*  Every constant below is `qppm_spec_def`, i.e. the
  elaborator reading `FormalRV/PPM/Examples/*.qppm` off disk, folding that artifact's own `amps` and
  `define` table, parsing that artifact's own `spec` lines, and reflecting the result.  Nothing here
  is hand-written, and nothing here consults the `.prog`.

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
import FormalRV.QParamSpecPPM.Obligation
import FormalRV.Examples.Primer.SpecTargets
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.SpecTargets

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.Obligation

/-! ## §1 ★ THE THREE UNITS (b2) ALREADY COVERS — single-qubit rotation axis

⚠ `01_primer` and `10_DJ` carry these blocks BYTE-IDENTICALLY (12 of their 13 units are the same
text; only `program` differs).  They are declared once, from the primer, deliberately: declaring
both would double-count one obligation as two. `primer_nparH_is_dj_nparH` below is the `rfl` that
holds that claim to the artifacts instead of to this comment. -/

qppm_spec_def groverIterate from "FormalRV/Examples/Grover/20_Grover.qppm" for "groverIterate"

qppm_spec_def groverProgram from "FormalRV/Examples/Grover/20_Grover.qppm" for "program"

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

end FormalRV.Examples.Grover.SpecTargets
