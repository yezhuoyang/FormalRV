import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamCompose

/-!
# Cain–Xu resource columns: context, parse pins and cost witnesses

This is the first module of the Cain–Xu `resource` columns in
`FormalRV.Audit.CainXu2026.ResourceProof`. It defines the evaluation context `cxCtx` (with
`cxCtx_vars` and the lookup `look_n`), pins the parsed `resource` lines of the first three leaf
gadgets (`qclaInitG_resource_is_the_parse`, `qclaInitP_resource_is_the_parse`,
`hadamards_resource_is_the_parse`) and gives their cost witnesses `initGCost`, `initPCost` and
`hadamardsCost`, read off the fixed leaf gate costs. The parsed program bindings it reads come from
`ProgramProof`. Every later module under `Resource/Logical/Gadgets/` builds on it. The columns
constrain five of `specCostOK`'s nine keys (`toffoli t clifford rot meas`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- `Binding` is the one that carries `ctxOf`; without it `cxCtx` below elaborates to an
--   `autoImplicit` and the whole file type-checks about nothing.  That is why
--   `autoImplicit` is off above — the same guard `FormalRV/Examples/MeasAdder/Gadgets.lean` sets,
--   for the same reason.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

/-! ## §1 The context

The context is built from the program's block (`cxTopReq`), because `ctxOf` reads the `q:` width off
the block it is given.

`ctxOf` sets `rbase` to that width, which is wrong for a gadget that owns records. Every gadget
proved in this file has `meas: 0` and no `c[…]` in its spec, so no `Space.c` band is read and the
value of `rbase` does not matter. Do not use this context for a measuring gadget. -/
noncomputable def cxCtx (dim n : Nat) : Ctx :=
  ctxOf cxTopReq dim [("n", n)]

theorem cxCtx_vars (dim n : Nat) :
    (cxCtx dim n).vars = [("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ))] := rfl

theorem look_n (dim n : Nat) : (cxCtx dim n).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtx_vars]

/-! ## §2 The parse pins

These lines are `rfl` against the parse, so a change of the `.prog` breaks them. -/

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

/-! ## §3 The cost witnesses — read off the frozen leaf costs, not invented -/

/-- `n` Toffolis: `xCtrlCost 2 = { t := 7, toff := 1 }`, `n` times. -/
def initGCost (n : Nat) : Cost := { t := 7 * n, toff := n }

/-- `n` CNOTs: `xCtrlCost 1 = { cliff := 1 }`, `n` times. -/
def initPCost (n : Nat) : Cost := { cliff := n }

/-- `n` Hadamards: `hCtrlCost 0 = { cliff := 1 }`, `n` times. -/
def hadamardsCost (n : Nat) : Cost := { cliff := n }

end FormalRV.Audit.CainXu2026.ResourceProof
