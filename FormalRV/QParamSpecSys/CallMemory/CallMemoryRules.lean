import FormalRV.QParamSpecSys.CallMemory.CallMemoryClosedFamily
import FormalRV.QParamSpecSys.Execution.LifetimePassiveSuffix

/-! Local rules for the canonical opaque-memory interpreter. A loop consumes a proved
state transition at each index; its caller need not construct or evaluate a list of boundary
states. Service, record and source obligations are deliberately separate from memory. -/
namespace FormalRV.QParamSpecSys.CallMemoryRules
open FormalRV.System.SysProg CallMemory Lifetimes CallMemoryClosedFamily
set_option autoImplicit false

def Triple (timing : SysParams) (env : String → Nat) (events : List Event)
    (pre post : CallMemory.State → Prop) : Prop :=
  ∀ before, pre before → ∃ after, run timing env events before = some after ∧ post after

theorem sequence {timing : SysParams} {env : String → Nat} {front rest : List Event}
    {pre middle post : CallMemory.State → Prop}
    (first : Triple timing env front pre middle) (second : Triple timing env rest middle post) :
    Triple timing env (front ++ rest) pre post := by
  intro before ready
  obtain ⟨mid, ran, valid⟩ := first before ready
  obtain ⟨after, tail, final⟩ := second mid valid
  refine ⟨after, ?_, final⟩
  rw [CallMemory.run_append, ran, Option.bind_some, tail]

theorem iterate {timing : SysParams} {env : String → Nat} (body : Nat → List Event)
    (invariant : Nat → CallMemory.State → Prop) (n : Nat)
    (localRun : ∀ i, i < n → Triple timing env (body i) (invariant i) (invariant (i+1))) :
    Triple timing env ((List.range n).flatMap body) (invariant 0) (invariant n) := by
  induction n with
  | zero => intro before ready; exact ⟨before, rfl, ready⟩
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact sequence (ih (fun i legal ↦ localRun i (Nat.lt_succ_of_lt legal)))
        (localRun n (Nat.lt_succ_self n))

theorem closed_call (timing : SysParams) (env : String → Nat) (id : Nat)
    (inputs : List Key) (entry bound : Nat) (summary : Summary) (scope : Scope inputs summary)
    (later : entry ≤ summary.start) (room : inputs.length+summary.privateSlots ≤ bound) :
    Triple timing env [.enter id summary, .leave id summary]
      (Closed inputs entry bound) (Closed inputs summary.finish bound) := by
  intro before ready
  exact ⟨returned before summary, roundtrip timing env id ready scope later,
    returned_closed ready scope later room⟩

def passiveAfter (env : String → Nat) (state : CallMemory.State) (op : SysOp) : CallMemory.State :=
  ⟨⟨state.outside.live, max state.outside.peak state.outside.live.length,
    op.startAt.toNs env⟩, [], max state.peak state.outside.live.length⟩

/-- A decoder has no quantum footprint, but its memory step still advances the caller clock.
The proof preserves both peaks even for an incoming state with a larger historical peak. -/
theorem passive_step {timing : SysParams} {env : String → Nat}
    {state : CallMemory.State} {op : SysOp} (closed : state.frames = [])
    (empty : LifetimePassiveSuffix.emptyFootprint env op) (shape : shapeOK env op = true)
    (later : state.outside.lastStart ≤ op.startAt.toNs env)
    (duration : (match op.kind with
      | .releaseAncilla _ => true
      | _ => decide (0 < opHoldNsAt timing env op.kind)) = true) :
    step timing env state (.primitive op) = some (passiveAfter env state op) := by
  obtain ⟨allocation, workspace, uses, frees⟩ := empty
  have valid : validStep timing env state.outside op = true := by
    simp [validStep, shape, later, allocation, workspace, uses, frees, unique]
    exact duration
  simp only [CallMemory.step, transition, unprotected, closed, List.all_nil, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Lifetimes.step, valid]
  simp [Lifetimes.advance, allocation, workspace, uses, frees, demand, passiveAfter]

theorem passive (timing : SysParams) (env : String → Nat) (op : SysOp)
    (inputs : List Key) (entry finish bound : Nat)
    (empty : LifetimePassiveSuffix.emptyFootprint env op) (shape : shapeOK env op = true)
    (later : entry ≤ op.startAt.toNs env) (ends : op.startAt.toNs env ≤ finish)
    (room : inputs.length ≤ bound)
    (duration : (match op.kind with
      | .releaseAncilla _ => true
      | _ => decide (0 < opHoldNsAt timing env op.kind)) = true) :
    Triple timing env [.primitive op] (Closed inputs entry bound) (Closed inputs finish bound) := by
  intro before ready
  have size := input_length ready
  refine ⟨passiveAfter env before op, ?_, ?_⟩
  · simp only [CallMemory.run, passive_step ready.frames empty shape (ready.clock.trans later) duration,
      Option.bind_some]
  · refine ⟨rfl, ready.keys, ?_, ends, ?_, ?_⟩
    · intro lease member
      exact (ready.ready lease member).trans (later.trans ends)
    · exact max_le ready.localPeak (size ▸ room)
    · exact max_le ready.peak (size ▸ room)

#verify_clean sequence
#verify_clean iterate
#verify_clean closed_call
#verify_clean passive_step
#verify_clean passive
end FormalRV.QParamSpecSys.CallMemoryRules
