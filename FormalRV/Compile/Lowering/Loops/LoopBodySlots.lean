import FormalRV.Compile.Lowering.Loops.LoopBodyLowering
import FormalRV.Compile.Lowering.Walk.Loop.LoopBinderContext

/-!
# Iteration-room inequalities for loop-body slots

This module derives all four iteration-room inequalities from the envelopes produced by accepted body
lowering: `index`, `start` and `finish` position the resource counters of an iteration, and `index_eval`,
`step` and `room` prove the slot arithmetic. These operations position resource counters only; relocating the
body instructions and its port and record exports remains a separate obligation.
-/

namespace FormalRV.Compile.LoopBodySlots

open FormalRV.QEC.Parametric (IdxExpr)
open LocalLowering (State bases)
open LoopBodyLowering (Result)
open TranslationValidation (Environment)
open EnvironmentTransport (bind)

def index (binder : String) (lo base pitch : IdxExpr) : IdxExpr :=
  .add base (.mul (.sub (.var binder) lo) pitch)

def free (binder : String) (state : State) : Prop :=
  IndexScope.absent binder state.physical = true ∧
    IndexScope.absent binder state.record = true ∧
    IndexScope.absent binder state.syndrome = true ∧
    IndexScope.absent binder state.bindings.next = true

def start (result : Result cfg entry serial source binder lo hi) (outer : State) : State :=
  { outer with
    physical := index binder lo outer.physical result.physical.upper
    record := index binder lo outer.record result.record.upper
    syndrome := index binder lo outer.syndrome result.syndrome.upper
    bindings :=
      { outer.bindings with
        next := index binder lo outer.bindings.next result.logical.upper } }

def finish (result : Result cfg entry serial source binder lo hi) (outer : State) : State :=
  let begin := start result outer
  { result.body.after with
    physical := .add begin.physical result.body.after.physical
    record := .add begin.record result.body.after.record
    syndrome := .add begin.syndrome result.body.after.syndrome
    bindings :=
      { result.body.after.bindings with
        next := .add begin.bindings.next result.body.after.bindings.next } }

theorem bind_eval (env : Environment) (binder : String) (value : Nat) (x : IdxExpr) :
    (bind env binder value).eval x =
      x.eval (IndexScope.bind (fun name ↦ (env.vars.lookup name).getD 0) binder value)
        env.arrays := by
  have scalars : (fun name ↦ ((bind env binder value).vars.lookup name).getD 0) =
      IndexScope.bind (fun name ↦ (env.vars.lookup name).getD 0) binder value := by
    funext name
    by_cases equal : name = binder
    · subst name; simp [EnvironmentTransport.bind, IndexScope.bind]
    · simp [EnvironmentTransport.bind, IndexScope.bind, List.lookup, equal,
        beq_eq_false_iff_ne.mpr equal]
  simp only [Environment.eval, scalars]
  rfl

theorem index_eval (env : Environment) (binder : String) (lo base pitch : IdxExpr)
    (loFree : IndexScope.absent binder lo = true)
    (baseFree : IndexScope.absent binder base = true)
    (pitchFree : IndexScope.absent binder pitch = true) (i : Nat) :
    (bind env binder (env.eval lo + i)).eval (index binder lo base pitch) =
      env.eval base + i * env.eval pitch := by
  change (bind env binder _).eval base +
    ((bind env binder _).eval (.var binder) - (bind env binder _).eval lo) *
      (bind env binder _).eval pitch = _
  rw [LoopBinderContext.eval_free env binder _ base baseFree,
    LoopBinderContext.eval_free env binder _ lo loFree,
    LoopBinderContext.eval_free env binder _ pitch pitchFree]
  have boundVar : (bind env binder (env.eval lo + i)).eval (.var binder) = env.eval lo + i := by
    simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
  rw [boundVar, Nat.add_sub_cancel_left]

/-- A bound certificate supplies the next-iteration room without a separate numeric premise. -/
theorem step (certificate : BoundInterval.Certificate binder lo hi x) (env : Environment)
    (base : IdxExpr) (loFree : IndexScope.absent binder lo = true)
    (baseFree : IndexScope.absent binder base = true) (i : Nat)
    (inside : i < env.eval hi - env.eval lo) :
    (bind env binder (env.eval lo + i)).eval
        (.add (index binder lo base certificate.upper) x) ≤
      (bind env binder (env.eval lo + (i + 1))).eval
        (index binder lo base certificate.upper) := by
  have bounded := (certificate.bounds (fun name ↦ (env.vars.lookup name).getD 0) env.arrays
    (env.eval lo + i) (by change env.eval lo ≤ env.eval lo + i; omega)
    (by change env.eval lo + i < env.eval hi; omega)).2
  change (bind env binder _).eval (index binder lo base certificate.upper) +
    (bind env binder _).eval x ≤ _
  rw [index_eval env binder lo base certificate.upper loFree baseFree certificate.upper_free,
    index_eval env binder lo base certificate.upper loFree baseFree certificate.upper_free,
    bind_eval]
  rw [Nat.add_mul, Nat.one_mul]
  change _ ≤ env.eval certificate.upper at bounded
  omega

/-- The computed envelopes simultaneously supply room in every resource namespace. -/
theorem room (result : Result cfg entry serial source binder lo hi) (env : Environment)
    (outer : State) (loFree : IndexScope.absent binder lo = true)
    (baseFree : free binder outer) (i : Nat) (inside : i < env.eval hi - env.eval lo) :
    ReservationTraversal.Ordered
      (bases (bind env binder (env.eval lo + i)) (finish result outer))
      (bases (bind env binder (env.eval lo + (i + 1))) (start result outer)) :=
  ⟨step result.physical env outer.physical loFree baseFree.1 i inside,
    step result.record env outer.record loFree baseFree.2.1 i inside,
    step result.syndrome env outer.syndrome loFree baseFree.2.2.1 i inside,
    step result.logical env outer.bindings.next loFree baseFree.2.2.2 i inside⟩

#verify_clean bind_eval
#verify_clean index_eval
#verify_clean step
#verify_clean room

end FormalRV.Compile.LoopBodySlots
