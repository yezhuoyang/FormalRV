import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamCompose

/-!
# GE2021 resource lane: program bindings, contexts, parse pins and cost witnesses

This module binds `GE2021.prog` for the GidneyEkera2021 resource lane (§1-§4): the gadget environment
`geGadgets`, the program `geProgC`, the defines `geDefs` and every parsed contract the lane uses (`geTopReq`
for `ge2021Ideal` and one `qparmspec_def` per gadget), pinned by `geGadgets_count` and
`geTopReq_names_its_unit`; the evaluation contexts (`geCtx`, `geCtxW`, `geCtx2`, `geCtxR`, `geCtxK`); the
parse pins of the leaf resource lines (`hadamards_resource_is_the_parse` and its siblings); and the cost
witnesses read off the leaf costs (`hadamardsCost`, `holdCtrlCost`, `copyWindowCost`, `expMeasCost`). Every
other module of the lane imports it, and the program binding lives here with its gadget environment so
semantic clients need no resource-program import. `Summary/ResourceProof` describes the lane as a whole,
including which of `specCostOK`'s nine keys it constrains (five: `toffoli t clifford rot meas`).

## Rebuilding

Lake does not track the elaborators' external file reads: after changing `.prog` sources, run
`python3 scripts/build/build_hoare.py` from the repository root.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §1 THE FILE, BOUND — every constant is the elaborator reading the artifact off disk -/

prog_env geGadgets from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
prog_def geProgC from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
qparmspec_defs geDefs from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"

qparmspec_def geTopReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "ge2021Ideal"
qparmspec_def geHadamardsReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "hadamards"
qparmspec_def geHoldCtrlReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "holdCtrl"
qparmspec_def geCopyWindowReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "copyWindowTo"
qparmspec_def geExpMeasReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "gExpAllMeasure"
qparmspec_def geRunwayAddReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "gRunwayAdd"
qparmspec_def geReadoutReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "readout"
qparmspec_def gePPReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "powerProduct"
qparmspec_def geMPPReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "maskedPhaseParity"
qparmspec_def geMulReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "mulInPlaceConst"
qparmspec_def geMulLowReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "mulFromLowConst"
qparmspec_def geCosetReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "cosetPrepFromZero"
qparmspec_def geQROMReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "unaryQROMSegCoh"
qparmspec_def geIQFTReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "gIdealIQFT"
qparmspec_def geUnlookReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "ge2021Unlookup"
qparmspec_def geLaRunwayReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "gLaRunwayAt"
qparmspec_def geLaRwAtReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "gLaRwAtLoaded"
qparmspec_def geMulAddReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "gMultiplyAddRwLoaded"
qparmspec_def geModExpReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog" for "gModExpIdealLoaded"

/-- The shape of the file, pinned, so a drifting `.prog` moves this line rather than leaving the
constants above silently rebound. -/
theorem geGadgets_count : geGadgets.length = 45 := rfl

/-- …and the program block is bound to the unit it NAMES.  `ge2021Ideal` is the COHERENT-QFT
program; the semi-classical one was deleted on purpose (see the `.prog`'s own §COHERENT note), so
there is exactly one program in this file and this line says which. -/
theorem geTopReq_names_its_unit : geTopReq.unit = "ge2021Ideal" := rfl

/-! ## §2 The context

Built from the PROGRAM's block, as every lane does, because `ctxOf` reads the `q:` width off the
block it is given.  Sound for the gadget columns below for a reason worth stating: `ctxOf` sets
`rbase` to that width and `gadget-slot-base-is-added-twice-by-the-spec-reader` records that this is
WRONG for a gadget that owns records — but `specCostOK` never reads `rbase`, only
`SExpr.evalF … v` against a `Cost` field.  **Do not reuse this context for a `specTriple`**,
where the `Space.c` band IS read and the `rbase` defect is live. -/
noncomputable def geCtx (dim n : Nat) : Ctx :=
  ctxOf geTopReq dim [("n", n)]

theorem geCtx_vars (dim n : Nat) :
    (geCtx dim n).vars = [("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ))] := rfl

theorem look_n (dim n : Nat) : (geCtx dim n).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtx_vars]

/-- The `copyWindowTo` context.  Its size name is `w`, not `n` — a block's `resource` line reads
its OWN parameter names, so a shared one-name context would have silently evaluated to `0`
(`specFreeName` vacuity). -/
noncomputable def geCtxW (dim w : Nat) : Ctx :=
  ctxOf geTopReq dim [("w", w)]

theorem geCtxW_vars (dim w : Nat) :
    (geCtxW dim w).vars = [("dim", ((dim : ℕ) : ℂ)), ("w", ((w : ℕ) : ℂ))] := rfl

theorem look_w (dim w : Nat) : (geCtxW dim w).lookupVar "w" = ((w : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxW_vars]

/-- The two-name context `gExpAllMeasure` needs (`numMults`, `wExp`). -/
noncomputable def geCtx2 (dim nm we : Nat) : Ctx :=
  ctxOf geTopReq dim [("numMults", nm), ("wExp", we)]

theorem geCtx2_vars (dim nm we : Nat) :
    (geCtx2 dim nm we).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("numMults", ((nm : ℕ) : ℂ)), ("wExp", ((we : ℕ) : ℂ))] := rfl

theorem look_numMults (dim nm we : Nat) :
    (geCtx2 dim nm we).lookupVar "numMults" = ((nm : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtx2_vars]

theorem look_wExp (dim nm we : Nat) :
    (geCtx2 dim nm we).lookupVar "wExp" = ((we : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtx2_vars]

/-- The three-name context `readout` needs.  `readout`'s own `resource` line reads `bits`,
`gSep` and `pieceLen`; a context missing any of them would evaluate that name to `0`
(`specFreeName` vacuity) and the column would be about a different number. -/
noncomputable def geCtxR (dim b g p : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", b), ("gSep", g), ("pieceLen", p)]

theorem geCtxR_vars (dim b g p : Nat) :
    (geCtxR dim b g p).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)),
       ("pieceLen", ((p : ℕ) : ℂ))] := rfl

theorem look_bits (dim b g p : Nat) :
    (geCtxR dim b g p).lookupVar "bits" = ((b : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxR_vars]

theorem look_gSep (dim b g p : Nat) :
    (geCtxR dim b g p).lookupVar "gSep" = ((g : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxR_vars]

theorem look_pieceLen (dim b g p : Nat) :
    (geCtxR dim b g p).lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxR_vars]

/-- The one-name context `powerProduct` needs.  Its size name is `k`, and §12 is a reminder of why
each block gets its own: `hadamards` calls the same quantity `n`, and a shared context would have
evaluated `k` to `0` (`specFreeName` vacuity) and proved a column about the constant `0`. -/
noncomputable def geCtxK (dim k : Nat) : Ctx :=
  ctxOf geTopReq dim [("k", k)]

theorem geCtxK_vars (dim k : Nat) :
    (geCtxK dim k).vars = [("dim", ((dim : ℕ) : ℂ)), ("k", ((k : ℕ) : ℂ))] := rfl

theorem look_k (dim k : Nat) : (geCtxK dim k).lookupVar "k" = ((k : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxK_vars]

/-! ## §3 The parse pins

`rfl` against the PARSE.  Every list here was `#eval`'d off the artifact before it was written
down — an obligation's shape IS the parse, and a hand-written list that merely looks right does not
close by `rfl`.  Note `copyWindowTo` has EIGHT entries and `gExpAllMeasure` SIX: the blocks
declare different key sets, which is exactly the sort of thing a guessed list gets wrong. -/

theorem hadamards_resource_is_the_parse :
    geHadamardsReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .var "n") ] := rfl

theorem holdCtrl_resource_is_the_parse :
    geHoldCtrlReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .lit 1), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .lit 1), (ResKey.ops, .lit 1)
      , (ResKey.qubits, .lit 1) ] := rfl

theorem copyWindowTo_resource_is_the_parse :
    geCopyWindowReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "w"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "w"), (ResKey.ops, .var "w") ] := rfl

theorem gExpAllMeasure_resource_is_the_parse :
    geExpMeasReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .mul (.var "numMults") (.var "wExp"))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .mul (.var "numMults") (.var "wExp"))
      , (ResKey.ops, .mul (.mul (.lit 2) (.var "numMults")) (.var "wExp")) ] := rfl

/-! ## §4 THE COST WITNESSES — read off the FROZEN leaf costs -/

/-- `n` Hadamards: `hCtrlCost 0 = some { cliff := 1 }`. -/
def hadamardsCost (n : Nat) : Cost := { cliff := n }

/-- One `X`: `xCtrlCost 0 = some { cliff := 1 }`. -/
def holdCtrlCost : Cost := { cliff := 1 }

/-- `w` CNOTs: `xCtrlCost 1 = some { cliff := 1 }`. -/
def copyWindowCost (w : Nat) : Cost := { cliff := w }

/-- `M` trips of `measure ; when c[…]: X`.  `Circ.costN? 0 … (.measure _ _)` is
`some { meas := 1 }` and `.cif` at zero accumulated controls costs its BODY, so each trip is
`{ cliff := 1, meas := 1 }`.  The `cif` arm is the load-bearing one: had the cost walk refused a
classically-conditioned body, this column would be `none` rather than wrong. -/
def expMeasCost (M : Nat) : Cost := { cliff := M, meas := M }

end FormalRV.Audit.GidneyEkera2021.ResourceProof

-- reparse-2026-08-29
