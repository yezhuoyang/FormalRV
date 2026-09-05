/-
  FormalRV.Examples.DJ.SpecTargets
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

namespace FormalRV.Examples.DJ.SpecTargets

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.Obligation
-- ⚠ `nparH` and `probe` are DECLARED IN THE PRIMER's targets (the two artifacts carry those
--   blocks byte-identically); the import alone does not bring the names into scope.
open FormalRV.Examples.Primer.SpecTargets

/-! ## §1 ★ THE THREE UNITS (b2) ALREADY COVERS — single-qubit rotation axis

⚠ `01_primer` and `10_DJ` carry these blocks BYTE-IDENTICALLY (12 of their 13 units are the same
text; only `program` differs).  They are declared once, from the primer, deliberately: declaring
both would double-count one obligation as two. `primer_nparH_is_dj_nparH` below is the `rfl` that
holds that claim to the artifacts instead of to this comment. -/

qppm_spec_def djProgram from "FormalRV/Examples/DJ/10_DJ.qppm" for "program"

example : djProgram.assumes.isSome && djProgram.ensures.isSome := by decide

qppm_spec_def djNparH from "FormalRV/Examples/DJ/10_DJ.qppm" for "nparH"

qppm_spec_def djProbe from "FormalRV/Examples/DJ/10_DJ.qppm" for "probe"


example : djNparH = nparH := by rfl

example : djProbe = probe := by rfl

/-! ## §4 ⚠⚠ NON-VACUITY — a witness for each target's precondition

Without these, `ppmSpecSat` for the unit is a theorem about the empty set. -/

/-! ⚠ `native_decide` IS NOT AVAILABLE HERE AND THAT IS NOT AN INCONVENIENCE.  `SProp'.holds`
evaluates through `SExpr.evalF`, which is ℂ-valued and `noncomputable`; there is no kernel
evaluation to appeal to.  The witness has to be exhibited and the arithmetic actually done, which is
the right shape — a satisfiability claim discharged by `decide` would be checking a `Bool` that the
obligation does not mention. -/

-- ⚠ THE `nparH` SATISFIABILITY WITNESS LIVES IN `Examples/Primer/SpecTargets.lean`, with the
--   block it is about.  The docstring that used to sit here was left behind by the split and
--   documented nothing — an orphaned `/-- … -/` is a parse error, not a stale comment.

end FormalRV.Examples.DJ.SpecTargets
