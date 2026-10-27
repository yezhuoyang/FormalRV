import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamCompose

/-!
# Cain–Xu resource lane: context, parse pins and cost witnesses

This module opens the Cain–Xu `resource` lane in `FormalRV.Audit.CainXu2026.ResourceProof`. It defines the
evaluation context `cxCtx` (with `cxCtx_vars` and the lookup `look_n`), pins the parsed `resource` lines of
the first three leaf gadgets (`qclaInitG_resource_is_the_parse`, `qclaInitP_resource_is_the_parse`,
`hadamards_resource_is_the_parse`) and gives their cost witnesses `initGCost`, `initPCost` and
`hadamardsCost`, read off the fixed leaf gate costs. The parsed program bindings it reads come from
`ProgramProof`. Every later module of the lane under `Resource/Logical/Gadgets/` builds on it; the lane
constrains five of `specCostOK`'s nine keys (`toffoli t clifford rot meas`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- `Binding` is the one that carries `ctxOf`; without it `cxCtx` below elaborates to an
--   `autoImplicit` and the whole file type-checks about nothing.  That is why
--   `autoImplicit` is OFF above — the same guard `FormalRV.Examples.MeasAdder.Gadgets.lean` sets, for the same reason.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

/-! ## §1 The context

Built from the PROGRAM's block (`cxTopReq`), as every lane does, because `ctxOf` reads the
`q:` width off the block it is given.  It is sound to use it for the gadgets below for a reason
worth stating rather than assuming: `ctxOf` sets `rbase` to that width, and
`gadget-slot-base-is-added-twice-by-the-spec-reader` records that this is WRONG for a gadget that
owns records — but every gadget proved in this file has `meas: 0` and no `c[…]` in its spec, so no
`Space.c` band is ever read and the `rbase` value cannot matter.  **Do not copy this context to a
MEASURING gadget without re-reading that memory.** -/
noncomputable def cxCtx (dim n : Nat) : Ctx :=
  ctxOf cxTopReq dim [("n", n)]

theorem cxCtx_vars (dim n : Nat) :
    (cxCtx dim n).vars = [("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ))] := rfl

theorem look_n (dim n : Nat) : (cxCtx dim n).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtx_vars]

/-! ## §2 The parse pins

`rfl` against the PARSE, so a drifting `.prog` moves these lines rather than silently changing
what the column below is about.  Every list here was `#eval`'d off the artifact before it was
written down (`scripts/probes/ProbeCainXuResource.lean`) — an obligation's shape is the parse, and a
hand-written list that merely looks right will not close by `rfl`. -/

theorem qclaInitG_resource_is_the_parse :
    cxInitGReq.resource =
      [ (ResKey.toffoli, .var "n"), (ResKey.t, .mul (.lit 7) (.var "n"))
      , (ResKey.clifford, .lit 0), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .mul (.lit 3) (.var "n")) ] := rfl

theorem qclaInitP_resource_is_the_parse :
    cxInitPReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .mul (.lit 2) (.var "n")) ] := rfl

theorem hadamards_resource_is_the_parse :
    cxHadamardsReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .var "n") ] := rfl

/-! ## §3 THE COST WITNESSES — read off the FROZEN leaf costs, not invented -/

/-- `n` Toffolis: `xCtrlCost 2 = { t := 7, toff := 1 }`, `n` times. -/
def initGCost (n : Nat) : Cost := { t := 7 * n, toff := n }

/-- `n` CNOTs: `xCtrlCost 1 = { cliff := 1 }`, `n` times. -/
def initPCost (n : Nat) : Cost := { cliff := n }

/-- `n` Hadamards: `hCtrlCost 0 = { cliff := 1 }`, `n` times. -/
def hadamardsCost (n : Nat) : Cost := { cliff := n }

end FormalRV.Audit.CainXu2026.ResourceProof

-- reparse-2026-08-29
