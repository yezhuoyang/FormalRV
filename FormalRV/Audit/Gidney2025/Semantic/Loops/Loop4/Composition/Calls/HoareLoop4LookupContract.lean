import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCells
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4AdderReadout

/-!
# Opening lookup of the fourth step and its parsed contract

The fourth step's opening lookup consumes its parsed coherent contract. The actual parent guard supplies every
child geometry and record requirement. `statement` and `args` are the parsed call (`source_shape`),
`argument_values` evaluates the arguments, `lookup_layout` gives the lookup's layout and `lower` its lowering.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LookupContract

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs gGadgets gL4StepReq)
open HoareLookupWriters LookupPP
open HoareLoop4Admission (StepGuard step_guard_iff)
open HoareLoop4Window (body callEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def statement : Circ := match body with
  | .seq _ (.seq lk _) => lk
  | _ => .skip

def args : List GExpr := [.var "w4", .add (.var "f") (.lit 1),
  .var "addrBase", .var "ppBase", .var "accBase", .lit 3, .var "tOff", .var "cb"]

theorem source_shape : statement = .call "lookupPP" args .idM := rfl

def values (v : String → Nat) : String → Nat
  | "a" => v "w4"
  | "W" => v "f" + 1
  | "posBase" => v "accBase"
  | "posStride" => 3
  | s => v s

theorem argument_values (v : String → Nat) (aenv : ArrEnv) :
    args.map (fun e ↦ e.eval (callEnv v) aenv) =
      [values v "a", values v "W", values v "addrBase", values v "ppBase",
        values v "posBase", values v "posStride", values v "tOff", values v "cb"] := rfl

theorem lookup_layout (v : String → Nat) (h : StepGuard v) : Layout (values v) := by
  have hf := (HoareLoop4AdderReadout.layout v h).records_fit
  rcases h with ⟨hw, _, _, _, _, _, _, _, har, hra, hap, _, _, _, hpt, htc, _, _⟩
  refine ⟨by change 0 < v "w4"; omega, by change 0 < v "f" + 1; omega,
    by change 0 < 3; decide, ?_, hap, hpt.trans htc, ?_⟩
  · change v "accBase" + 3 * (v "f" + 1) ≤ v "addrBase"; omega
  · change v "cb" + (2 ^ v "w4" - v "w4" - 1) ≤ v "dim"
    have := Nat.lt_two_pow_self (n := v "w4")
    unfold HoareLoop4AdderReadout.recordBase at hf
    omega

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 13) (callEnv v) statement).toBaseCom
      aenv (v "dim") (callEnv v) 0 =
        some (HoareLookupContract.command (values v) (arrAt aenv "Tanf")) := by
  rw [source_shape]
  exact lookupPP_call_lower (v "dim") _ _ _ _ _ _ _ _ G aenv (callEnv v) args
    (argument_values v aenv)


#verify_clean source_shape
#verify_clean lookup_layout

end FormalRV.Audit.Gidney2025.HoareLoop4LookupContract
