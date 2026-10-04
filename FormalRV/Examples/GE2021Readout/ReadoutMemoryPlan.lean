import FormalRV.Examples.GE2021Readout.ReadoutSourceLayout
import FormalRV.QParamSpecSys.SourceAssembly.SourceActionProjection
import FormalRV.QParamSpecSys.CallContracts.CompositeScope

/-! Compact caller actions, with every summary bound to its saved implementation. This is
the exact input for the remaining readout memory composition, not a successful execution
claim. The projection never visits the 6,084-instruction extraction body at a call site. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutMemoryPlan
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def calls (globals : Bindings) : SourceActionProjection.Calls
  | locals, offset, "surfaceRound", [data, ancilla, _], time =>
      [.call (ExtractionMemory.summary (data.eval (envOf (locals ++ globals)))
        (ancilla.eval (envOf (locals ++ globals))) (SourceCompletion.start globals locals offset time))]
  | _, _, _, _, _ => []

theorem local_exact (globals locals : Bindings) (active : List String) (offset : Nat)
    (name : String) (args : List IdxExpr) (time : Time) (allowed : (name == "surfaceRound") = true)
    (source : SourceFamilyAssembly.HasSource Input.program.gadgets globals locals active offset
      (.call name args time)) :
    (ReadoutSourceLayout.family globals locals active offset name args time allowed source).actions =
      calls globals locals offset name args time := by
  have same : name = "surfaceRound" := of_decide_eq_true allowed
  subst name
  have arity := (ReadoutSourceLayout.call_context source).2.1
  rcases args with _ | ⟨data, _ | ⟨ancilla, _ | ⟨syndrome, rest⟩⟩⟩
  all_goals try simp at arity
  have tail : rest = [] := by simpa using arity
  subst rest
  have context := ReadoutSourceLayout.call_context source
  exact (ReadoutSourceLayout.family globals locals active offset "surfaceRound"
    [data, ancilla, syndrome] time allowed source).layout.actions_unique
    (ExtractionMemory.callBlock globals locals active offset data ancilla syndrome time
      context.1 context.2.2).layout

def actions (globals locals : Bindings) (epoch : Nat) :=
  SourceActionProjection.actions globals (calls globals) locals epoch Input.readout.body

theorem exact (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies ReadoutAssembly.scope (locals ++ globals)) :
    (ReadoutSourceLayout.body globals locals epoch active fresh supplied).actions =
      actions globals locals epoch :=
  SourceActionProjection.exact (ReadoutSourceLayout.family globals) (calls globals)
    (local_exact globals) Input.readout.body locals active epoch _ _

theorem root_exact : ReadoutSourceLayout.root.actions =
    actions Input.program.witness ReadoutAssembly.locals 0 :=
  exact _ _ _ _ (by rfl) ReadoutAssembly.root_scope

#verify_clean local_exact
#verify_clean exact
#verify_clean root_exact
end FormalRV.Examples.GE2021Readout.ReadoutMemoryPlan
