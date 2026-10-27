import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3ParentSyntax
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Call

/-!
# A2 inner call in the candidate's parsed parent

This module places the actual inner call in the candidate's parsed parent `gLoop3` (`statement`,
`parent_statement`) and derives what the call needs to consume the conditional step: its values and
context (`values`, `context`, `context_values`), its evaluated arguments (`argument_values`; all thirteen
circuit arguments remain the actual evaluated arguments), and the step's `requires` from the parent
layout (`requires`). The local assertion places its classical origin at the parent's persistent-record
base.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2ParentCall

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Layout (Layout slot)
open HoareLoop3A2Calls (candidate)
open HoareLoop3A2Family (row)
open ResourceProof (gDefs)

def statement : Circ := match GadgetEnv.find candidate "gLoop3" with
  | some d => match d.body with
    | .seq _ (.seq _ (.seq _ (.seq (.forRange _ _ _
        (.seq (.forRange _ _ _ s) _)) _))) => s
    | _ => .skip
  | none => .skip

theorem parent_statement : statement = HoareLoop3StepUse.statement := rfl

def values (v : String → Nat) (j k : Nat) : String → Nat
  | "top" => v "recBase"
  | s => HoareLoop3Layout.values v j k s

def context (c : Ctx) (v : String → Nat) (j k : Nat) : Ctx :=
  { (HoareLoop3StepUse.context c v j k).withVar "top" (v "recBase" : ℂ) with
    rbase := v "recBase" }

theorem context_values (c : Ctx) (v : String → Nat) (j k : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (context c v j k).lookupVar n = (values v j k n : ℂ) := by
  intro n
  by_cases hn : n = "top"
  · subst n; simp [context, values, Ctx.withVar, Ctx.lookupVar]
  · simpa [context, values, hn, Ne.symm hn, Ctx.withVar, Ctx.lookupVar] using
      HoareLoop3StepUse.context_values c v j k hv n

theorem argument_values (v : String → Nat) (j k : Nat) (aenv : ArrEnv) :
    HoareLoop3StepUse.args.map
      (fun e ↦ e.eval (HoareLoop3StepUse.callEnv v j k) aenv) =
        HoareLoop3A2InstantiatedLeaves.params.map (values v j k) := by
  rw [HoareLoop3StepUse.argument_values]
  rfl

theorem requires (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (j k : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "W3b") :
    SProp'.holds gDefs F (context c v j k) row.requires := by
  have old := HoareLoop3Layout.step_requires F (HoareLoop3StepUse.context c v j k)
    v h j k hj0 hj hk (HoareLoop3StepUse.context_values c v j k hv)
  have old' : SProp'.holds gDefs F (context c v j k)
      HoareLoop3RecordGuard.stepRow.requires := by
    simpa only [HoareLoop3RecordGuard.stepRow, SProp'.holds, evalF_add_any,
      evalF_sub_any, evalF_mul_any, evalF_pow_any, evalF_var_any, evalF_lit_any,
      context, Ctx.withVar, Ctx.lookupVar, List.find?_cons, String.reduceBEq,
      Option.map_some, Option.getD_some] using old
  have bound : SProp'.holds gDefs F (context c v j k)
      (.cmp .le (.var "top") (.var "rslot")) :=
    holds_le _ _ _ _ _ (v "recBase") (slot v j k)
      (valN_var _ _ _ _ _ (context_values c v j k hv "top"))
      (valN_var _ _ _ _ _ (context_values c v j k hv "rslot"))
      (by unfold slot; omega)
  unfold row HoareLoop3RecordGuard.stepRow at *
  simp only [SProp'.holds] at *
  tauto


#verify_clean parent_statement
#verify_clean context_values
#verify_clean argument_values
#verify_clean requires

end FormalRV.Audit.Gidney2025.HoareLoop3A2ParentCall
