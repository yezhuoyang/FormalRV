import FormalRV.Compile.NativePlan.NativePlanCalls
import Mathlib.Data.List.Nodup

/-! The source/generated call interface and its four-space summary. The width-to-body link is
the existing native-plan check; this module proves the summary's binding/allocation boundary. -/
namespace FormalRV.Compile.CallSummary

open FormalRV.QEC.Parametric (IdxExpr)
open NativeLoweringPlan TranslationValidation

structure Signature where
  parameters : List String
  dataFamily : String
  logicalFamily : String

def Signature.generated (s : Signature) : List String :=
  ["rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase",
    s.dataFamily, s.logicalFamily]

def Signature.names (s : Signature) : List String := s.parameters ++ s.generated

def Signature.check (s : Signature) : Bool := decide s.names.Nodup

theorem source_generated_disjoint (s : Signature) (checked : s.check = true) :
    List.Disjoint s.parameters s.generated := by
  have unique : (s.parameters ++ s.generated).Nodup := of_decide_eq_true checked
  exact unique.disjoint

structure Summary where
  signature : Signature
  checked : signature.check = true
  widths : Resources

structure Invocation where
  bindings : List (String × IdxExpr)
  arguments : List IdxExpr
  finish : Resources

def instantiate (summary : Summary) (actuals : List IdxExpr) (dataBase : IdxExpr)
    (start : Resources) (dataFamily logicalFamily : String) (rank : Option String) :
    Option Invocation :=
  if actuals.length = summary.signature.parameters.length then
    let bindings := summary.signature.parameters.zip actuals
    some ⟨bindings,
      actuals ++ [dataBase, start.physical, start.logical, start.syndrome, start.records,
        .var dataFamily, .var logicalFamily],
      NativePlanCalls.finish start summary.widths bindings rank⟩
  else none

variable {summary : Summary} {actuals : List IdxExpr} {base : IdxExpr} {start : Resources}
  {df lf : String} {rank : Option String} {invocation : Invocation}

theorem wrong_arity_refused
    (wrong : actuals.length ≠ summary.signature.parameters.length) :
    instantiate summary actuals base start df lf rank = none := by
  simp [instantiate, wrong]

theorem accepted_binding
    (accepted : instantiate summary actuals base start df lf rank = some invocation) :
    actuals.length = summary.signature.parameters.length ∧
    invocation.bindings = summary.signature.parameters.zip actuals ∧
    invocation.arguments = actuals ++
      [base, start.physical, start.logical, start.syndrome, start.records, .var df, .var lf] ∧
    invocation.finish = NativePlanCalls.finish start summary.widths invocation.bindings rank := by
  unfold instantiate at accepted
  split at accepted
  · cases accepted
    exact ⟨‹_›, rfl, rfl, rfl⟩
  · contradiction

/-- Each resource coordinate advances by its own simultaneously instantiated width. -/
theorem accepted_resources
    (accepted : instantiate summary actuals base start df lf rank = some invocation)
    (env : Environment) :
    env.eval invocation.finish.syndrome = env.eval start.syndrome +
      env.eval (NativePlanCalls.demand invocation.bindings rank summary.widths.syndrome) ∧
    env.eval invocation.finish.physical = env.eval start.physical +
      env.eval (NativePlanCalls.demand invocation.bindings rank summary.widths.physical) ∧
    env.eval invocation.finish.logical = env.eval start.logical +
      env.eval (NativePlanCalls.demand invocation.bindings rank summary.widths.logical) ∧
    env.eval invocation.finish.records = env.eval start.records +
      env.eval (NativePlanCalls.demand invocation.bindings rank summary.widths.records) := by
  rw [(accepted_binding accepted).2.2.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

#verify_clean source_generated_disjoint
#verify_clean wrong_arity_refused
#verify_clean accepted_binding
#verify_clean accepted_resources

end FormalRV.Compile.CallSummary
