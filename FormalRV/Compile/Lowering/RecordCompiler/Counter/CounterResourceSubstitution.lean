import FormalRV.Compile.Lowering.Scoped.ScopedDescendingBudget
import FormalRV.Compile.Lowering.RecordCompiler.LoopPairContext
import FormalRV.Compile.Lowering.RecordCompiler.Counter.CounterRecordSummary

/-!
# Resource bounds in the descending source binder

This module checks resource bounds in the decreasing source binder while emitting positions in the
ascending allocation counter: `args` and `positions` substitute the source binder in the resource
expressions only, and emitted instructions and target environments are unchanged. `fixed`,
`environment`, `index`, `offset`, `bases_eq`, `at_iteration` and `initial` relate the substituted
positions to the counter iterations.
-/

namespace FormalRV.Compile.CounterResourceSubstitution

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedSequenceRecords (State)
open ScopedResourceWindows (bases position)
open EnvironmentTransport (bind Equivalent)

def args (counter binder : String) (hi : IdxExpr) :=
  [(counter, CounterRecordSummary.reverseIndex binder hi)]

def positions (counter binder : String) (hi : IdxExpr) (state : State) : State :=
  let sub := CallSubstitution.index (args counter binder hi)
  ⟨⟨{ state.position.bindings with next := sub state.position.bindings.next },
    { state.position.position with
      physical := sub (position state).physical
      record := sub (position state).record
      syndrome := sub (position state).syndrome }⟩, state.records⟩

def free (name : String) (state : State) : Bool :=
  IndexScope.absent name (position state).physical &&
    IndexScope.absent name (position state).record &&
    IndexScope.absent name (position state).syndrome &&
    IndexScope.absent name state.position.bindings.next

theorem fixed (env : Environment) (name : String) (value : Nat)
    (offsets : ProgramRelocation.Offsets) (state : State)
    (offsetFree : ScopedLoopExitState.offsetFree name offsets = true)
    (stateFree : free name state = true) :
    bases (bind env name value) offsets (position state) = bases env offsets (position state) := by
  obtain ⟨⟨⟨op, orc⟩, os⟩, ol⟩ := Bool.and_eq_true_iff.mp offsetFree |>.imp_left
    (fun h ↦ Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp)
  obtain ⟨⟨⟨sp, sr⟩, ss⟩, sl⟩ := Bool.and_eq_true_iff.mp stateFree |>.imp_left
    (fun h ↦ Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp)
  change IndexScope.absent name (position state).bindings.next = true at sl
  simp only [bases,
    LoopBinderContext.eval_free env name value _ op,
    LoopBinderContext.eval_free env name value _ orc,
    LoopBinderContext.eval_free env name value _ os,
    LoopBinderContext.eval_free env name value _ ol,
    LoopBinderContext.eval_free env name value _ sp,
    LoopBinderContext.eval_free env name value _ sr,
    LoopBinderContext.eval_free env name value _ ss,
    LoopBinderContext.eval_free env name value _ sl]

theorem environment (env : Environment) (counter binder : String) (hi : IdxExpr) (value : Nat)
    (upperFree : IndexScope.absent binder hi = true) (different : counter ≠ binder) :
    Equivalent (CallSubstitution.bind (bind env binder value) (args counter binder hi))
      (LoopPairContext.environment env counter binder (env.eval hi - 1 - value) value) := by
  have reverse : (bind env binder value).eval (CounterRecordSummary.reverseIndex binder hi) =
      env.eval hi - 1 - value := by
    change (bind env binder value).eval hi - 1 - (bind env binder value).eval (.var binder) = _
    rw [LoopBinderContext.eval_free env binder value hi upperFree]
    simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
  change Equivalent (bind (bind env binder value) counter
    ((bind env binder value).eval (CounterRecordSummary.reverseIndex binder hi))) _
  rw [reverse]
  exact RecursiveRecordBinderContext.commute env binder counter value _ different

theorem index (env : Environment) (counter binder : String) (hi e : IdxExpr) (value : Nat)
    (upperFree : IndexScope.absent binder hi = true) (different : counter ≠ binder) :
    (bind env binder value).eval (CallSubstitution.index (args counter binder hi) e) =
      (LoopPairContext.environment env counter binder (env.eval hi - 1 - value) value).eval e :=
  (CallSubstitution.index_eval _ _ _).trans
    ((environment env counter binder hi value upperFree different).eval e)

theorem offset (env : Environment) (counter binder : String) (hi e : IdxExpr) (value : Nat)
    (upperFree : IndexScope.absent binder hi = true) (different : counter ≠ binder)
    (free : IndexScope.absent counter e = true) :
    (bind env binder value).eval e =
      (LoopPairContext.environment env counter binder (env.eval hi - 1 - value) value).eval e := by
  have result := (environment env counter binder hi value upperFree different).eval e
  change (bind (bind env binder value) counter _).eval e = _ at result
  rwa [LoopBinderContext.eval_free _ counter _ e free] at result

theorem bases_eq (env : Environment) (counter binder : String) (hi : IdxExpr)
    (offsets : ProgramRelocation.Offsets) (state : State) (value : Nat)
    (upperFree : IndexScope.absent binder hi = true) (different : counter ≠ binder)
    (offsetFree : ScopedLoopExitState.offsetFree counter offsets = true) :
    bases (bind env binder value) offsets (position (positions counter binder hi state)) =
      bases (LoopPairContext.environment env counter binder (env.eval hi - 1 - value) value)
        offsets (position state) := by
  obtain ⟨⟨⟨physical, record⟩, syndrome⟩, logical⟩ :=
    Bool.and_eq_true_iff.mp offsetFree |>.imp_left (fun h ↦
      Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp)
  simp only [bases, positions, position, ScopedRecursiveContext.entry,
    index env counter binder hi _ value upperFree different,
    offset env counter binder hi _ value upperFree different physical,
    offset env counter binder hi _ value upperFree different record,
    offset env counter binder hi _ value upperFree different syndrome,
    offset env counter binder hi _ value upperFree different logical]

theorem at_iteration (env : Environment) (counter binder : String) (hi : IdxExpr)
    (offsets : ProgramRelocation.Offsets) (state : State) (i : Nat) (inside : i < env.eval hi)
    (upperFree : IndexScope.absent binder hi = true) (different : counter ≠ binder)
    (offsetFree : ScopedLoopExitState.offsetFree counter offsets = true) :
    bases (bind env binder (env.eval hi - 1 - i)) offsets
      (position (positions counter binder hi state)) =
      bases (LoopPairContext.environment env counter binder i (env.eval hi - 1 - i)) offsets
        (position state) := by
  rw [bases_eq env counter binder hi offsets state _ upperFree different offsetFree]
  have reversed : env.eval hi - 1 - (env.eval hi - 1 - i) = i := by omega
  rw [reversed]

theorem initial (env : Environment) (counter binder : String) (hi : IdxExpr)
    (offsets : ProgramRelocation.Offsets) (state : State)
    (upperFree : IndexScope.absent binder hi = true) (different : counter ≠ binder)
    (offsetFree : ScopedLoopExitState.offsetFree counter offsets = true) :
    bases (bind env binder (env.eval hi - 1)) offsets
      (position (positions counter binder hi state)) =
      bases (LoopPairContext.environment env counter binder 0 (env.eval hi - 1)) offsets
        (position state) := by
  rw [bases_eq env counter binder hi offsets state _ upperFree different offsetFree, Nat.sub_self]

#verify_clean fixed
#verify_clean environment
#verify_clean index
#verify_clean offset
#verify_clean bases_eq
#verify_clean at_iteration
#verify_clean initial

end FormalRV.Compile.CounterResourceSubstitution
