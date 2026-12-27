import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordSubstitution

/-!
# Record summary of a two-binder descending loop

This module returns an execution-counter range from a two-binder descending history, with capture-checked
substitution in its body: `summary` substitutes `reverseIndex` for the source binder, and `generate` produces
a `Certificate`. `environment`, `Certificate.execution`, `Certificate.returned` and `Certificate.tracks` prove
that the representation preserves newest-first write order rather than merely the set of iteration indices. No
new summary constructor is needed.
-/

namespace FormalRV.Compile.CounterRecordSummary

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Tracks)
open RecursiveRecordHistory (Execution)
open GuardedPreparationCursor (Cursor)
open EnvironmentTransport (bind Equivalent)

def reverseIndex (counter : String) (hi : IdxExpr) : IdxExpr :=
  .sub (.sub hi (.lit 1)) (.var counter)

def args (counter binder : String) (hi : IdxExpr) := [(binder, reverseIndex counter hi)]

def summary (counter binder : String) (hi : IdxExpr) (body : Summary) : Summary :=
  .range counter (.lit 0) hi (RecursiveRecordSubstitution.substitute (args counter binder hi) body)

structure Certificate (counter binder : String) (hi : IdxExpr) (body : Summary) : Prop where
  upperFree : IndexScope.absent counter hi = true
  captureSafe : RecursiveRecordSubstitution.checked (args counter binder hi) body = true

def generate (counter binder : String) (hi : IdxExpr) (body : Summary) :
    Option (PLift (Certificate counter binder hi body)) :=
  if upperFree : IndexScope.absent counter hi = true then
    if captureSafe : RecursiveRecordSubstitution.checked (args counter binder hi) body = true then
      some ⟨⟨upperFree, captureSafe⟩⟩
    else none
  else none

theorem environment (env : Environment) (counter binder : String) (hi : IdxExpr) (i : Nat)
    (free : IndexScope.absent counter hi = true) :
    Equivalent (CallSubstitution.bind (bind env counter i) (args counter binder hi))
      (bind (bind env counter i) binder (env.eval hi - 1 - i)) := by
  have value : (bind env counter i).eval (reverseIndex counter hi) = env.eval hi - 1 - i := by
    change (bind env counter i).eval hi - 1 - (bind env counter i).eval (.var counter) = _
    rw [LoopBinderContext.eval_free env counter i hi free]
    simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
  change Equivalent (bind (bind env counter i) binder
    ((bind env counter i).eval (reverseIndex counter hi))) _
  rw [value]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Certificate.execution (certificate : Certificate counter binder hi body) (env : Environment)
    (states : Nat → ExecutionSimulation.Records)
    (steps : ∀ i < env.eval hi,
      Execution (bind (bind env counter i) binder (env.eval hi - 1 - i)) body
      (states i) (states (i + 1))) :
    Execution env (summary counter binder hi body) (states 0) (states (env.eval hi)) := by
  have each (i : Nat) (inside : i < env.eval hi) :=
    RecursiveRecordSubstitution.execution (bind env counter i) (args counter binder hi) body
      certificate.captureSafe (RecursiveContextTransport.execution
        (environment env counter binder hi i certificate.upperFree).symm (steps i inside))
  simpa only [summary, Environment.eval, nexpr_eval, Nat.sub_zero, Nat.zero_add] using!
    Execution.range env counter (.lit 0) hi
      (RecursiveRecordSubstitution.substitute (args counter binder hi) body) states
      (fun i inside ↦ by
        simpa only [Environment.eval, nexpr_eval, Nat.zero_add] using! each i inside)

theorem Certificate.returned (certificate : Certificate counter binder hi body) (env : Environment)
    (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval hi, ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
      Execution (bind (bind env counter i) binder (env.eval hi - 1 - i)) body
        before.records final.records) :
    ∀ final ∈ cursors (env.eval hi), ∃ before ∈ cursors 0,
      Execution env (summary counter binder hi body) before.records final.records := by
  intro final member
  obtain ⟨nodes, first, last, transitions⟩ := RecursiveRecordHistory.path
    (fun i ↦ bind (bind env counter i) binder (env.eval hi - 1 - i)) (fun _ ↦ body)
    cursors (env.eval hi)
    steps final member
  exact ⟨nodes 0, first, last ▸ certificate.execution env (fun i ↦ (nodes i).records) transitions⟩

theorem Certificate.tracks (certificate : Certificate counter binder hi body) (env : Environment)
    (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval hi, ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
      Execution (bind (bind env counter i) binder (env.eval hi - 1 - i)) body
        before.records final.records)
    (initial : ∀ c ∈ cursors 0, Tracks env imports c.records) :
    ∀ c ∈ cursors (env.eval hi),
      Tracks env (.seq imports (summary counter binder hi body)) c.records := by
  intro final member
  obtain ⟨before, present, history⟩ := certificate.returned env cursors steps final member
  exact history.tracks (initial before present)

#verify_clean generate
#verify_clean environment
#verify_clean Certificate.execution
#verify_clean Certificate.returned
#verify_clean Certificate.tracks

end FormalRV.Compile.CounterRecordSummary
