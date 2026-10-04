import FormalRV.Compile.Lowering.Scoped.RecursiveRecordSubstitution

/-! A descending history is an ascending execution-counter range with capture-checked
substitution in its body. The representation preserves newest-first write order, rather than
merely preserving the set of iteration indices. No new summary constructor is needed. -/
namespace FormalRV.Compile.DescendingRecordSummary

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Tracks)
open RecursiveRecordHistory (Execution)
open GuardedPreparationCursor (Cursor)
open EnvironmentTransport (bind Equivalent)

def reverseIndex (binder : String) (hi : IdxExpr) : IdxExpr :=
  .sub (.sub hi (.lit 1)) (.var binder)

def args (binder : String) (hi : IdxExpr) := [(binder, reverseIndex binder hi)]

def summary (binder : String) (hi : IdxExpr) (body : Summary) : Summary :=
  .range binder (.lit 0) hi (RecursiveRecordSubstitution.substitute (args binder hi) body)

structure Certificate (binder : String) (hi : IdxExpr) (body : Summary) : Prop where
  upperFree : IndexScope.absent binder hi = true
  captureSafe : RecursiveRecordSubstitution.checked (args binder hi) body = true

def generate (binder : String) (hi : IdxExpr) (body : Summary) :
    Option (PLift (Certificate binder hi body)) :=
  if upperFree : IndexScope.absent binder hi = true then
    if captureSafe : RecursiveRecordSubstitution.checked (args binder hi) body = true then
      some ⟨⟨upperFree, captureSafe⟩⟩
    else none
  else none

theorem environment (env : Environment) (binder : String) (hi : IdxExpr) (i : Nat)
    (free : IndexScope.absent binder hi = true) :
    Equivalent (CallSubstitution.bind (bind env binder i) (args binder hi))
      (bind env binder (env.eval hi - 1 - i)) := by
  have value : (bind env binder i).eval (reverseIndex binder hi) = env.eval hi - 1 - i := by
    change (bind env binder i).eval hi - 1 - (bind env binder i).eval (.var binder) = _
    rw [LoopBinderContext.eval_free env binder i hi free]
    simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
  change Equivalent (bind (bind env binder i) binder
    ((bind env binder i).eval (reverseIndex binder hi))) _
  rw [value]
  exact RecursiveRecordBinderContext.shadow env binder i _

theorem Certificate.execution (certificate : Certificate binder hi body) (env : Environment)
    (states : Nat → ExecutionSimulation.Records)
    (steps : ∀ i < env.eval hi, Execution (bind env binder (env.eval hi - 1 - i)) body
      (states i) (states (i + 1))) :
    Execution env (summary binder hi body) (states 0) (states (env.eval hi)) := by
  have each (i : Nat) (inside : i < env.eval hi) :=
    RecursiveRecordSubstitution.execution (bind env binder i) (args binder hi) body
      certificate.captureSafe (RecursiveContextTransport.execution
        (environment env binder hi i certificate.upperFree).symm (steps i inside))
  simpa only [summary, Environment.eval, nexpr_eval, Nat.sub_zero, Nat.zero_add] using
    Execution.range env binder (.lit 0) hi
      (RecursiveRecordSubstitution.substitute (args binder hi) body) states
      (fun i inside ↦ by
        simpa only [Environment.eval, nexpr_eval, Nat.zero_add] using each i inside)

theorem Certificate.returned (certificate : Certificate binder hi body) (env : Environment)
    (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval hi, ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
      Execution (bind env binder (env.eval hi - 1 - i)) body before.records final.records) :
    ∀ final ∈ cursors (env.eval hi), ∃ before ∈ cursors 0,
      Execution env (summary binder hi body) before.records final.records := by
  intro final member
  obtain ⟨nodes, first, last, transitions⟩ := RecursiveRecordHistory.path
    (fun i ↦ bind env binder (env.eval hi - 1 - i)) (fun _ ↦ body) cursors (env.eval hi)
    steps final member
  exact ⟨nodes 0, first, last ▸ certificate.execution env (fun i ↦ (nodes i).records) transitions⟩

theorem Certificate.tracks (certificate : Certificate binder hi body) (env : Environment)
    (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval hi, ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
      Execution (bind env binder (env.eval hi - 1 - i)) body before.records final.records)
    (initial : ∀ c ∈ cursors 0, Tracks env imports c.records) :
    ∀ c ∈ cursors (env.eval hi), Tracks env (.seq imports (summary binder hi body)) c.records := by
  intro final member
  obtain ⟨before, present, history⟩ := certificate.returned env cursors steps final member
  exact history.tracks (initial before present)

#verify_clean generate
#verify_clean environment
#verify_clean Certificate.execution
#verify_clean Certificate.returned
#verify_clean Certificate.tracks

end FormalRV.Compile.DescendingRecordSummary
