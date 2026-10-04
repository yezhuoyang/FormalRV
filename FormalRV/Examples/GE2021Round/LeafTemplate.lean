import FormalRV.Examples.GE2021Round.LeafInput
import FormalRV.QParamSpecSys.Materialize.PrimitiveInstantiation
import FormalRV.QParamSpecSys.Normalization.NamedOperandTemplate

/-! One checked source template for every relocated extraction call. The parsed primitive
body is inspected once; arbitrary caller parameters do not replay its execution proof. -/
namespace FormalRV.Examples.GE2021Round.LeafTemplate
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize Resource
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

sys_trace templates := Lifetimes.flatten LeafInput.gadget.body

theorem flat : Lifetimes.flatten LeafInput.gadget.body = some templates := by rfl

def bindings (data ancilla syndrome : Nat) : Bindings :=
  [("dbase", data), ("abase", ancilla), ("cbase", syndrome)]

def ops (globals : Bindings) (data ancilla syndrome epoch : Nat) :=
  templates.map (instantiateOp (bindings data ancilla syndrome ++ globals) epoch)

theorem seed_closed : templates.all (opClosed (bindings 0 0 0)) = true := by decide +kernel

theorem bound_present (globals : Bindings) (data ancilla syndrome : Nat) (name : String)
    (present : bound (bindings 0 0 0) name = true) :
    bound (bindings data ancilla syndrome ++ globals) name = true := by
  cases hd : ("dbase" == name) <;> cases ha : ("abase" == name) <;>
    cases hc : ("cbase" == name) <;>
    simp_all [bound, bindings, List.find?_cons]

theorem closed (globals : Bindings) (data ancilla syndrome : Nat) :
    templates.all (opClosed (bindings data ancilla syndrome ++ globals)) = true := by
  apply List.all_eq_true.mpr
  intro op member
  have seed := List.all_eq_true.mp seed_closed op member
  simp only [opClosed, List.all_eq_true] at seed ⊢
  intro expr inside
  exact ParameterScope.closure_transfer
    (bound_present globals data ancilla syndrome) (seed expr inside)

theorem source (gadgets : List SysGadget) (globals : Bindings)
    (data ancilla syndrome epoch : Nat) (active : List String) :
    Expands gadgets globals (bindings data ancilla syndrome) active epoch
      LeafInput.gadget.body (ops globals data ancilla syndrome epoch) :=
  PrimitiveInstantiation.source flat (closed globals data ancilla syndrome)

theorem base_exact : LeafInput.leafOps = ops [] 0 0 0 0 :=
  LeafInput.source.unique (source program.gadgets [] 0 0 0 0 ["surfaceRound"])

def quantum : Reg → String | .anc => "abase" | _ => "dbase"
def classical : CReg → String := fun _ ↦ "cbase"
def qDelta (data ancilla : Nat) : Reg → Nat | .anc => ancilla | _ => data
def cDelta (syndrome : Nat) : CReg → Nat := fun _ ↦ syndrome

theorem shape : templates.all (NamedOperandTemplate.operation quantum classical) = true := by
  decide +kernel

theorem normalized (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    (ops globals data ancilla syndrome epoch).map (OperandNormalization.operation program.env) =
      (LeafInput.leafOps.map
        (RegisterOffset.operation program.env (qDelta data ancilla) (cDelta syndrome))).map
          (ClockTranslation.operation program.env epoch) := by
  rw [base_exact]
  simp only [ops, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro op member
  exact NamedOperandTemplate.operation_normalized quantum classical
    (bindings 0 0 0 ++ []) (bindings data ancilla syndrome ++ globals) program.env
    (qDelta data ancilla) (cDelta syndrome)
    (by intro reg; cases reg <;> rfl) (by intro reg; cases reg <;> rfl)
    (by intro reg; cases reg <;> simp [quantum, qDelta, envOf, bindings])
    (by intro reg; cases reg <;> rfl) (by intro reg; cases reg <;> rfl)
    (by intro reg; cases reg <;> simp [classical, cDelta, envOf, bindings])
    epoch op (List.all_eq_true.mp shape op member)

theorem operation_count (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    (ops globals data ancilla syndrome epoch).length = 6084 := by
  have count : templates.length = 6084 := by decide +kernel
  simpa only [ops, List.length_map] using count

#verify_clean flat
#verify_clean seed_closed
#verify_clean bound_present
#verify_clean closed
#verify_clean source
#verify_clean base_exact
#verify_clean shape
#verify_clean normalized
#verify_clean operation_count
end FormalRV.Examples.GE2021Round.LeafTemplate
