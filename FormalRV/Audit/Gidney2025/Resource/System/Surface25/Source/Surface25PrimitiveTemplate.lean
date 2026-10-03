import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25LocalSource
import FormalRV.QParamSpecSys.PrimitiveInstantiation
import FormalRV.QParamSpecSys.ParameterScope
import FormalRV.QParamSpecSys.ResourceReflection

/-! The unchanged parsed extraction gadget, instantiated at arbitrary data, ancilla and
syndrome bases and entry times. One saved primitive syntax list supplies every instance;
the source proof retains all arithmetic trees and never substitutes a normalized trace. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25PrimitiveTemplate
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys Materialize
open Surface25Completion Surface25LocalSource
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

sys_trace templates := Lifetimes.flatten gadget.body

theorem flat : Lifetimes.flatten gadget.body = some templates := by rfl

def bindings (data ancilla syndrome : Nat) : Bindings :=
  [("dbase", data), ("abase", ancilla), ("cbase", syndrome)]

def ops (data ancilla syndrome epoch : Nat) :=
  templates.map (instantiateOp (bindings data ancilla syndrome) epoch)

theorem seed_closed : templates.all (opClosed (bindings 0 0 0)) = true := by decide +kernel

theorem bound_same (data ancilla syndrome : Nat) (name : String) :
    bound (bindings data ancilla syndrome) name = bound (bindings 0 0 0) name := by
  cases hd : ("dbase" == name) <;> cases ha : ("abase" == name) <;>
    cases hc : ("cbase" == name) <;>
    simp only [bound, bindings, List.find?_cons, hd, ha, hc, Bool.false_eq_true,
      Bool.true_eq, if_false, if_true, List.find?_nil, Option.isSome_none, Option.isSome_some]

theorem closed (data ancilla syndrome : Nat) :
    templates.all (opClosed (bindings data ancilla syndrome)) = true := by
  apply List.all_eq_true.mpr
  intro op member
  have seed := List.all_eq_true.mp seed_closed op member
  simp only [opClosed, List.all_eq_true] at seed ⊢
  intro expr inside
  exact ParameterScope.closure_transfer
    (fun name present ↦ by rw [bound_same]; exact present) (seed expr inside)

theorem source (data ancilla syndrome epoch : Nat) (active : List String) :
    Expands program.gadgets program.witness (bindings data ancilla syndrome) active epoch
      gadget.body (ops data ancilla syndrome epoch) := by
  apply PrimitiveInstantiation.source flat
  exact closed data ancilla syndrome

theorem base_exact : Surface25LocalMemory.bodyOps = ops 0 0 0 0 :=
  Surface25LocalSource.source.unique (source 0 0 0 0 ["surfaceRound"])

theorem operation_count (data ancilla syndrome epoch : Nat) :
    (ops data ancilla syndrome epoch).length = 5208 := by
  have count : templates.length = 5208 := by decide +kernel
  simpa only [ops, List.length_map] using count

#verify_clean flat
#verify_clean seed_closed
#verify_clean bound_same
#verify_clean closed
#verify_clean source
#verify_clean base_exact
#verify_clean operation_count
end FormalRV.Audit.SystemPaperInputs.Surface25PrimitiveTemplate
