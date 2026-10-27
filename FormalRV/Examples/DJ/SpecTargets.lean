import FormalRV.QParamSpecPPM.Semantics.Obligation
import FormalRV.Examples.Primer.SpecTargets
import FormalRV.QParamSpecPPM.Surface.SourceRowSurface

/-!
# Deutsch–Jozsa spec rows parsed from `DJ.qppm`

This module declares the Deutsch–Jozsa obligations as parsed constants: `qppm_source_row_def` reads the `program`,
`nparH` and `probe` rows of `FormalRV/Examples/DJ/DJ.qppm` beside the source rows of `DJ.prog` (`djProgram`,
`djNparH`, `djProbe`), so no obligation is written by hand and a row with an unresolved name is refused. `rfl`
examples check that the rows DJ shares with the primer equal those of `FormalRV.Examples.Primer.SpecTargets`, and
`djProgram_transport`, `djNparH_transport` and `djProbe_transport` prove that the artifact's printed rows are the
exact rows transported with each unit's logical-error term. `ppmSpecSat` itself is not discharged here.

A unit's rotation axis is counted without the gadget's parity ancilla: a quarter-rotation gadget for axis
`P` measures `P ⊗ Z anc[0]`, so a single-qubit `H` would otherwise show up as two Pauli factors.

`ppmSpecSat b …` with an unsatisfiable `b.pre` is true and says nothing, so every target needs a companion
satisfiability witness (§4; the `nparH` witness `nparH_is_satisfiable` lives with its block in the primer's
targets), and a unit without one is not to be reported as proved even once `ppmSpecSat` is discharged.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.SpecTargets

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.Obligation
-- `nparH` and `probe` are DECLARED IN THE PRIMER's targets (the two artifacts carry those
--   blocks byte-identically); the import alone does not bring the names into scope.
open FormalRV.Examples.Primer.SpecTargets

/-! ## §1 THE THREE UNITS (b2) ALREADY COVERS — single-qubit rotation axis

`primer` and `DJ` carry these blocks BYTE-IDENTICALLY (12 of their 13 units are the same
text; only `program` differs).  They are declared once, from the primer, deliberately: declaring
both would double-count one obligation as two. `primer_nparH_is_dj_nparH` below is the `rfl` that
holds that claim to the artifacts instead of to this comment. -/

qppm_source_row_def djProgram from "FormalRV/Examples/DJ/DJ.qppm"
  source_prog "FormalRV/Examples/DJ/DJ.prog" for "program"

example : djProgram.assumes.isSome && djProgram.ensures.isSome := by decide

qppm_source_row_def djNparH from "FormalRV/Examples/DJ/DJ.qppm"
  source_prog "FormalRV/Examples/DJ/DJ.prog" for "nparH"

qppm_source_row_def djProbe from "FormalRV/Examples/DJ/DJ.qppm"
  source_prog "FormalRV/Examples/DJ/DJ.prog" for "probe"


example : djNparH = nparH := by rfl

example : djProbe = probe := by rfl

-- …and the two artifacts PRINT the same rows for them, bound included.
example : djNparH_artifact = nparH_artifact := by rfl

example : djProbe_artifact = probe_artifact := by rfl

/-! ## §4 NON-VACUITY — a witness for each target's precondition

Without these, `ppmSpecSat` for the unit is a theorem about the empty set. -/

/-! `native_decide` IS NOT AVAILABLE HERE AND THAT IS NOT AN INCONVENIENCE.  `SProp'.holds`
evaluates through `SExpr.evalF`, which is ℂ-valued and `noncomputable`; there is no kernel
evaluation to appeal to.  The witness has to be exhibited and the arithmetic actually done, which is
the right shape — a satisfiability claim discharged by `decide` would be checking a `Bool` that the
obligation does not mention. -/

-- THE `nparH` SATISFIABILITY WITNESS LIVES IN `Examples/Primer/SpecTargets.lean`, with the
--   block it is about.  The docstring that used to sit here was left behind by the split and
--   documented nothing — an orphaned `/-- … -/` is a parse error, not a stale comment.

/-! ## §T THE PRINTED ROWS ARE THE TRANSPORT OF THESE EXACT ROWS (P8 v3, 2026-10-03)

Each artifact row now carries its own error bound `within ||Tr_anc(.)||_1 <= E_g + 2 * (L_g)`, its
outcomes relaxed by the same (`=` split into two one-sided bounds).  The constants above are the
SOURCE's exact rows, read by the strict reader in this artifact's own `amps`/`define` table
(`qppm_source_row_def`); `X_artifact` is the row the artifact prints (`SpecText.artRow`).  The
kernel checks that the printed row is `SpecText.transportRow` of the exact one with the unit's own
logical-error term `L_g = pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I` (`L = pL * N_L + pT * N_T +
pI * N_I` for the program) and no synthesis budget.  Everything proved above about the exact rows
is unchanged. -/

open FormalRV.Descent.Passes in
theorem djProgram_transport :
    SpecText.transportRow (SpecText.Row.ofBlock djProgram none) "program" none
      (some SpecText.programLterm) = some djProgram_artifact := by
  qppm_kernel_rfl

open FormalRV.Descent.Passes in
theorem djNparH_transport :
    SpecText.transportRow (SpecText.Row.ofBlock djNparH none) "nparH" none
      (some (SpecText.gadgetLterm "nparH" ["n", "base"])) = some djNparH_artifact := by
  qppm_kernel_rfl

open FormalRV.Descent.Passes in
theorem djProbe_transport :
    SpecText.transportRow (SpecText.Row.ofBlock djProbe none) "probe" none
      (some (SpecText.gadgetLterm "probe" [])) = some djProbe_artifact := by
  qppm_kernel_rfl

#verify_clean FormalRV.Examples.DJ.SpecTargets.djProgram_transport
#verify_clean FormalRV.Examples.DJ.SpecTargets.djNparH_transport
#verify_clean FormalRV.Examples.DJ.SpecTargets.djProbe_transport

end FormalRV.Examples.DJ.SpecTargets
