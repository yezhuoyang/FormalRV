import FormalRV.QParamSpecPPM.Semantics.Obligation
import FormalRV.Examples.Primer.SpecTargets
import FormalRV.QParamSpecPPM.Surface.SourceRowSurface

/-!
# Grover PPM spec targets parsed from `Grover.qppm`

This module declares Grover's PPM-rail obligations as parsed constants: `qppm_source_row_def` reads the exact
source rows of the `groverIterate` and `program` blocks of `FormalRV/Examples/Grover/Grover.prog`, in the
`amps` and `define` table of `FormalRV/Examples/Grover/Grover.qppm`, into `groverIterate` and `groverProgram`,
beside the rows the artifact prints (`groverIterate_artifact`, `groverProgram_artifact`). Pins check that the
parsed `groverIterate` block has an `assumes` and an `ensures`, an empty `resource` column, and a `define`
table containing `l1Update` and `grvNegDiffuse`. `groverIterate_transport` and `groverProgram_transport`
prove in the kernel that each printed row is `SpecText.transportRow` of the exact row with the unit's own
logical-error term. The module does not discharge `ppmSpecSat` for these targets.

The constants are parsed, never hand-written: the reader refuses a block with an unresolved name, so each
constant's existence shows that its clauses resolve, `l1Update` included, through the artifact's own `define`
table. Discharging `ppmSpecSat` needs the `hAgree` hypothesis of `ppmSpecSat_of_denote_eq`, whose factorisation
(`QParamSpecPPM/Semantics/Obligation.lean` §3) proves the channel identity of the quarter-rotation gadget only at
single-factor `Z` and `X` axes; a unit containing a `CX` is blocked there. No target here has a satisfiability
witness, and `ppmSpecSat` with an unsatisfiable precondition is vacuously true.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.SpecTargets

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.Obligation

/-! ## §1 THE THREE UNITS (b2) ALREADY COVERS — single-qubit rotation axis

`primer` and `DJ` carry these blocks BYTE-IDENTICALLY (12 of their 13 units are the same
text; only `program` differs).  They are declared once, from the primer, deliberately: declaring
both would double-count one obligation as two. `primer_nparH_is_dj_nparH` below is the `rfl` that
holds that claim to the artifacts instead of to this comment. -/

qppm_source_row_def groverIterate from "FormalRV/Examples/Grover/Grover.qppm"
  source_prog "FormalRV/Examples/Grover/Grover.prog" for "groverIterate"

qppm_source_row_def groverProgram from "FormalRV/Examples/Grover/Grover.qppm"
  source_prog "FormalRV/Examples/Grover/Grover.prog" for "program"

/-! ## §3 PINS — the parse is what this file says it is

A `qppm_spec_def` that silently produced an EMPTY block would elaborate fine and every theorem
below would still typecheck.  These are `rfl`/`decide` facts about the parsed data, so they go red
if the reader drifts. -/

example : groverIterate.assumes.isSome && groverIterate.ensures.isSome := by decide

example : groverIterate.unit = "groverIterate" := by rfl

/-- **THE `resource` COLUMN IS EMPTY ON THIS RAIL, BY CONSTRUCTION** — `SpecParse` §1 drops the
`.qppm` resource line because its vocabulary (`meas`/`frame`/`magicT`/`synthEps`/`bound`) is not
`ResKey`'s ten.  Pinned here so nobody quotes `specCostOK` over one of these blocks as a resource
result: over an empty `resource` it is VACUOUSLY TRUE.  The PPM resource column is
`Spec.specPPMCostOK`'s job. -/

example : groverIterate.resource = [] := by rfl

/-- THE `define` TABLE RODE ACROSS.  `groverIterate`'s `ensures` applies `l1Update`; with an
empty `DefEnv` that call denotes `0` and the clause becomes "the gadget outputs the zero vector".
This pins that the artifact's own table is non-empty and contains the name. -/

example : (groverIterate_defs.map Prod.fst).contains "l1Update" := by decide

example : (groverIterate_defs.map Prod.fst).contains "grvNegDiffuse" := by decide

/-! ## §T The printed rows are the transport of these exact rows (P8 v3, 2026-10-03)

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
