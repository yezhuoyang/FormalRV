/-
  FormalRV.Audit.CainXu2026.Resource.Bindings — §1-§3: **THE CONTEXT, THE PARSE PINS AND THE COST
  WITNESSES.**

  Split out of the 9,482-line `CainXu2026/ResourceProof.lean` on 2026-08-26.  Content is
  BYTE-IDENTICAL to §1-§3 of that file; only the module boundary is new.  See
  `FormalRV/Audit/CainXu2026/ResourceProof.lean`'s header for what the lane is and which of
  `specCostOK`'s nine keys it constrains (five: `toffoli t clifford rot meas`).

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  The `prog_env`/`qparmspec_def`
  bindings this file reads come from `CainXu2026/ProgramProof.lean`; after editing
  `CainXu2026.prog`, touch THAT file or the constants below silently keep the OLD parse.

  Everything downstream imports this.
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamCompose

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- ⚠ `Binding` is the one that carries `ctxOf`; without it `cxCtx` below elaborates to an
--   `autoImplicit` and the whole file type-checks about nothing.  That is why
--   `autoImplicit` is OFF above — the same guard `FormalRV.Examples.MeasAdder.Gadgets.lean` sets, for the same reason.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

/-! ## §1 THE CONTEXT

⚠ Built from the PROGRAM's block (`cxTopReq`), as every lane does, because `ctxOf` reads the
`q:` width off the block it is given.  ★ It is sound to use it for the gadgets below for a reason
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

/-! ## §2 ★★★ THE PARSE PINS

⚠ `rfl` against the PARSE, so a drifting `.prog` moves these lines rather than silently changing
what the column below is about.  ★ Every list here was `#eval`'d off the artifact before it was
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
