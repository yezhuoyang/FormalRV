import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareModAddSub
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryPlacement

/-!
# Subtraction wrapper at a caller's data offset

This module states the subtraction wrapper's source assertions at a caller's data offset (`source_contract`)
and its lowering there (`call_lower`). The child source contract supplies the arithmetic; physical records
do not move.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareModAddSubPlacement

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open ResourceProof (gDefs gGadgets)
open HoareModAddSub HoareAddNoCarryPlacement

/-! RETIRED (2026-09-16): `requires_of_layout` discharged the OLD per-basis `requires`; the
coherent row's `requires` (at the placement binder) is `HoareModAddSubCoherent.requires_of_layout`.
`source_contract` below never depended on this unit's row: it is the ADDER's placed contract read
through this wrapper's cells, and stays as the readout chain's interface. -/

theorem source_contract (F dim off bits cb a b : Nat) (c : Ctx)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (hc : c.lookupVar "cb" = (cb : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (ha : c.lookupVar "a" = (a : ℂ)) (hb : c.lookupVar "b" = (b : ℂ))
    (hwidth : 1 ≤ bits) (hsep : off+3*(bits+1) ≤ cb) (hfit : cb+bits ≤ dim)
    (ha' : a < 2^(bits+1)) (hb' : b < 2^(bits+1)) :
    Triple (satCells dim ((writerCells gDefs F c input).map (placeCell off (bits+1))))
      (ConstAdders.addNoCarryComAt dim off (bits+1) cb)
      (satCells dim ((writerCells gDefs F c output).map (placeCell off (bits+1)))) := by
  let cc := c.withVar "n" ((bits+1 : Nat) : ℂ)
  have hcn : cc.lookupVar "n" = ((bits+1 : Nat) : ℂ) := rfl
  have hcc : cc.lookupVar "cb" = (cb : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar] using hc
  have hcd : cc.lookupVar "dim" = (dim : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar] using hd
  have hca : cc.lookupVar "a" = (a : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar] using ha
  have hcb : cc.lookupVar "b" = (b : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar] using hb
  have h := (HoareAddNoCarryPlacement.source_contract F dim off (bits+1) cb a b cc
    hcn hcc hcd hca hcb (by omega) hsep (by simpa using hfit) ha' hb').2
  rw [HoareAddNoCarry.input_cells F (bits+1) cb a b cc hcn hcc hca hcb (by omega),
    HoareAddNoCarry.output_cells F (bits+1) a b cc hcn hca hcb] at h
  rwa [input_cells F bits cb a b c hw hc ha hb, output_cells F bits a b c hw ha hb]

/-- Lower arbitrary evaluated arguments through the real wrapper and its real adder child. -/
theorem call_lower (dim off bits cb G : Nat) (env : VarEnv) (aenv : ArrEnv)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = [bits, cb]) :
    (elabAt gGadgets aenv (G+21) env (.call "gidneyModAddSub" args .idM)).toBaseCom
      aenv dim env off = some (ConstAdders.addNoCarryComAt dim off (bits+1) cb) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) = [.lit bits, .lit cb] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using
      congrArg (List.map GExpr.lit) he
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "gidneyModAddSub" = some d := ⟨_, rfl⟩
  have heq : elabAt gGadgets aenv (G+21) env (.call "gidneyModAddSub" args .idM) =
      elabAt gGadgets aenv (G+21) env
        (.call "gidneyModAddSub" [.lit bits, .lit cb] .idM) := by
    rw [elab_call_idM gGadgets aenv (G+20) env hd args rfl,
      elab_call_idM gGadgets aenv (G+20) env hd _ rfl, hlit]
    rfl
  rw [heq]
  change (elabAt gGadgets aenv (G+20) env
    (.call "gidneyAddNoCarry" [.lit (bits+1), .lit cb] .idM)).toBaseCom
      aenv dim env off = _
  exact MeasAdderShared.g_addNoCarry_lower dim off (bits+1) cb G env env aenv

#verify_clean source_contract
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareModAddSubPlacement
