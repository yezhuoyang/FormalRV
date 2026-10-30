import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.MaskedPhase
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.UnlookPhaseup

/-!
# The parsed row of `ge2021UnlookPhaseup`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookPhaseupRow` that read no
program: `mppCtx_binds`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookPhaseupRow` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### The `ge2021UnlookPhaseup` row -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (posOf tripOff)
open GEWordContract
open Matrix

theorem mppCtx_binds (c : Ctx) (dim W kL kH pl ph tv cb : Nat) :
    Binds (bindCtx c (mppBinds dim W kL kH pl ph tv cb)) (mppBinds dim W kL kH pl ph tv cb) := by
  intro p hp
  simp only [mppBinds, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bindCtx, Ctx.lookupVar]

end GEFullStatePilot
