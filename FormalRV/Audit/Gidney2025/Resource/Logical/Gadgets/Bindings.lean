import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamCompose
import FormalRV.Examples.MeasAdder.Resource

/-!
# Gidney 2025 resource lane: program bindings, context, parse pins and cost witnesses

This module opens the Gidney 2025 `resource` lane in `FormalRV.Audit.Gidney2025.ResourceProof`. It binds the
program and spec halves of `Gidney2025.prog` (`gGadgets`, `gProgC`, `gDefs` and the spec blocks, with the
pins `gGadgets_count` and `gTopReq_names_its_unit`), defines the context `gCtx` with its lookups, pins the
parsed `resource` lines of the five leaf gadgets (`cxCascade_resource_is_the_parse`,
`scatterBand_resource_is_the_parse`, `mxDescending_resource_is_the_parse`,
`mzDescending_resource_is_the_parse`, `ventCorrectAt_resource_is_the_parse`) and gives their cost witnesses
(`cxCascadeCost`, `scatterBandCost`, `mxDescCost`, `mzDescCost`, `ventCorrectCost`), read off the fixed leaf
costs. Every later module of the lane builds on it; the lane constrains five of `specCostOK`'s nine keys
(`toffoli t clifford rot meas`).

## Refreshing the parse

Lake does not track the elaborators' reads of the `.prog` source. After editing it, run
`python3 scripts/build/build_hoare.py` from the repository root, which reparses the reachable bindings.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §1 The program and spec halves, from the file

Nothing below is hand-written: every constant is the elaborator reading `Gidney2025.prog` off
disk through `parseChecked`, the door `prog_def` uses. -/

prog_env gGadgets from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
prog_def gProgC from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
qparmspec_defs gDefs from "FormalRV/Audit/Gidney2025/Gidney2025.prog"

qparmspec_def gTopReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gidney2025"
qparmspec_def gPrimesReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gPrimes"
qparmspec_def gCxCascadeReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "cxCascade"
qparmspec_def gScatterBandReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "scatterBand"
qparmspec_def gMxDescReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "mxDescending"
qparmspec_def gMzDescReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "mzDescending"
qparmspec_def gVentCorrectReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "ventCorrectAt"

/-- The shape of the file, pinned, so a drifting `.prog` moves this line. -/
theorem gGadgets_count : gGadgets.length = 52 := rfl

/-- …and the program block is bound to the unit it NAMES. -/
theorem gTopReq_names_its_unit : gTopReq.unit = "gidney2025" := rfl

/-! ## §2 The context

Built from the PROGRAM's block (`gTopReq`), as every lane does, because `ctxOf` reads the `q:`
width off the block it is given.

**AND HERE THAT CHOICE HAD TO BE JUSTIFIED, NOT COPIED.**  `gadget-slot-base-is-added-twice-by-
the-spec-reader` records that `ctxOf`'s `rbase` is WRONG for a gadget that owns records — and three
of the five gadgets below (`mxDescending`, `mzDescending`, `ventCorrectAt`) DO touch the classical
register.  It is still sound HERE for a reason that is specific and checkable: `specCostOK` reads
only `b.resource`, a list of `SExpr`s, and evaluates them with `SExpr.evalF`, which never consults
`Ctx.rbase`.  ⇒ the `rbase` field cannot move any theorem in this file.  **It would move a
`specTriple`, and this file proves none.** -/
noncomputable def gCtx (dim n maskBits W width : Nat) : Ctx :=
  ctxOf gTopReq dim [("n", n), ("maskBits", maskBits), ("W", W), ("width", width)]

theorem gCtx_vars (dim n maskBits W width : Nat) :
    (gCtx dim n maskBits W width).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ)), ("maskBits", ((maskBits : ℕ) : ℂ))
      , ("W", ((W : ℕ) : ℂ)), ("width", ((width : ℕ) : ℂ)) ] := rfl

theorem look_n (dim n maskBits W width : Nat) :
    (gCtx dim n maskBits W width).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

theorem look_maskBits (dim n maskBits W width : Nat) :
    (gCtx dim n maskBits W width).lookupVar "maskBits" = ((maskBits : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

theorem look_W (dim n maskBits W width : Nat) :
    (gCtx dim n maskBits W width).lookupVar "W" = ((W : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

theorem look_width (dim n maskBits W width : Nat) :
    (gCtx dim n maskBits W width).lookupVar "width" = ((width : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

/-! ## §3 The parse pins

`rfl` against the PARSE.  Every list here was `#eval`'d off the artifact
(`scripts/probes/ProbeGidneyResource.lean`) before it was written down — an obligation's shape is the
parse, and a hand-written list that merely looks right will not close by `rfl`.

NOTE THE RAGGED KEY COUNTS.  `cxCascade` ships SIX keys, `scatterBand` NINE, the other three
SEVEN.  A single nine-long `rcases` chain copied from the Cain–Xu lane would not have matched any
of them; measuring first is what caught that. -/

theorem cxCascade_resource_is_the_parse :
    gCxCascadeReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0)
      , (ResKey.meas, .lit 0), (ResKey.clifford, .var "n"), (ResKey.ops, .var "n") ] := rfl

theorem scatterBand_resource_is_the_parse :
    gScatterBandReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0)
      , (ResKey.meas, .lit 0), (ResKey.clifford, .var "maskBits"), (ResKey.depth, .lit 1)
      , (ResKey.width, .var "maskBits"), (ResKey.ops, .var "maskBits")
      , (ResKey.qubits, .var "maskBits") ] := rfl

theorem mxDescending_resource_is_the_parse :
    gMxDescReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0)
      , (ResKey.meas, .var "W"), (ResKey.clifford, .mul (.lit 2) (.var "W"))
      , (ResKey.ops, .mul (.lit 3) (.var "W")), (ResKey.qubits, .var "W") ] := rfl

theorem mzDescending_resource_is_the_parse :
    gMzDescReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0)
      , (ResKey.meas, .var "W"), (ResKey.clifford, .var "W")
      , (ResKey.ops, .mul (.lit 2) (.var "W")), (ResKey.qubits, .var "W") ] := rfl

theorem ventCorrectAt_resource_is_the_parse :
    gVentCorrectReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0)
      , (ResKey.meas, .lit 0), (ResKey.clifford, .var "width"), (ResKey.ops, .var "width")
      , (ResKey.qubits, .var "width") ] := rfl

/-! ## §4 THE COST WITNESSES — read off the FROZEN leaf costs, not invented

`xCtrlCost 0 = xCtrlCost 1 = hCtrlCost 0 = some { cliff := 1 }` and `rzCost 0 = { cliff := 1 }`
(`FormalRV/QParam/GateLang.lean` §8a, FROZEN).  `Circ.measure` charges `{ meas := 1 }` and
`Circ.cif` is TRANSPARENT — it charges its body — which is why `mxDescending`'s trip is `2` Clifford
and `mzDescending`'s is `1`. -/

/-- `n` CNOTs. -/
def cxCascadeCost (n : Nat) : Cost := { cliff := n }
/-- `maskBits` Hadamards. -/
def scatterBandCost (maskBits : Nat) : Cost := { cliff := maskBits }
/-- `W` trips of `H` + `measure` + `cif (X)`. -/
def mxDescCost (W : Nat) : Cost := { cliff := 2 * W, meas := W }
/-- `W` trips of `measure` + `cif (X)`. -/
def mzDescCost (W : Nat) : Cost := { cliff := W, meas := W }
/-- `width` trips of `cif (Z)` — the vent's phase correction. -/
def ventCorrectCost (width : Nat) : Cost := { cliff := width }

end FormalRV.Audit.Gidney2025.ResourceProof

-- reparse-2026-08-29: forces lake to re-elaborate after a `.prog` edit

-- reparse-2026-08-30: `gidney2025`.requires gained four wire-layout clauses (see the .prog).
-- reparse-2026-08-30b: `lookupPP`.requires gained `ppBase + 2^a <= cb` (see the .prog).

-- reparse-2026-08-30b: `.prog` comment updated (clause text unchanged).
