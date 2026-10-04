import FormalRV.QParamSpecSys.CallMemory.CallMemoryIterations

/-! Canonical call IDs are local bookkeeping, distinct from qubit and record identities.
Injective rebasing preserves the complete memory transition, including matching returns.
This lets repeated mixed blocks reuse one saved event proof with fresh global IDs.
-/
namespace FormalRV.QParamSpecSys.CallMemoryIds
open FormalRV.System.SysProg CallMemory
set_option autoImplicit false

def frame (rename : Nat → Nat) (item : Nat × Summary) : Nat × Summary :=
  (rename item.1, item.2)

def state (rename : Nat → Nat) (before : State) : State :=
  { before with frames := before.frames.map (frame rename) }

def event (rename : Nat → Nat) : Event → Event
  | .primitive op => .primitive op
  | .enter id summary => .enter (rename id) summary
  | .leave id summary => .leave (rename id) summary

@[simp] theorem event_time (env : String → Nat) (rename : Nat → Nat) (item : Event) :
    (event rename item).time env = item.time env := by cases item <;> rfl

@[simp] theorem event_rank (rename : Nat → Nat) (item : Event) :
    (event rename item).rank = item.rank := by cases item <;> rfl

theorem transition (timing : SysParams) (env : String → Nat) (rename : Nat → Nat)
    (injective : Function.Injective rename) (before : State) (item : Event) :
    CallMemory.transition timing env (state rename before) (event rename item) =
      (CallMemory.transition timing env before item).map
        (fun result ↦ (result.1, result.2.map (frame rename))) := by
  have equal (a b : Nat) : (rename a == rename b) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, injective.eq_iff]
  cases item with
  | primitive op =>
    simp only [event, CallMemory.transition, state, unprotected, List.all_map,
      Function.comp_def, frame]
    split <;> cases Lifetimes.step timing env before.outside op <;> simp_all
  | enter id summary =>
    simp only [event, CallMemory.transition, state, List.any_map, Function.comp_def,
      frame, equal, unprotected, List.all_map]
    split_ifs <;> first | contradiction | simp only [Option.map_some, Option.map_none,
      List.map_append, List.map_cons, List.map_nil, frame]
  | leave id summary =>
    simp only [event, CallMemory.transition, state, List.any_map, Function.comp_def,
      frame, Prod.ext_iff, injective.eq_iff]
    split_ifs <;> first | contradiction | simp only [Option.map_some, Option.map_none,
      List.filter_map, frame, Function.comp_def, bne, equal]

theorem step (timing : SysParams) (env : String → Nat) (rename : Nat → Nat)
    (injective : Function.Injective rename) (before : State) (item : Event) :
    CallMemory.step timing env (state rename before) (event rename item) =
      (CallMemory.step timing env before item).map (state rename) := by
  simp only [CallMemory.step, transition timing env rename injective]
  cases CallMemory.transition timing env before item with
  | none => rfl
  | some result => simp [state, demand, frame, List.map_map, Function.comp_def]

theorem run (timing : SysParams) (env : String → Nat) (rename : Nat → Nat)
    (injective : Function.Injective rename) (items : List Event) (before : State) :
    CallMemory.run timing env (items.map (event rename)) (state rename before) =
      (CallMemory.run timing env items before).map (state rename) := by
  induction items generalizing before with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.map_cons, CallMemory.run, step timing env rename injective]
    cases CallMemory.step timing env before item with
    | none => rfl
    | some next => simpa only [Option.map_some, Option.bind_some] using ih next

theorem indexed (base first : Nat) (actions : List Action) :
    CallMemoryIterations.indexed (base + first) actions =
      (CallMemoryIterations.indexed first actions).map (event (base + ·)) := by
  induction actions generalizing first with
  | nil => rfl
  | cons action rest ih =>
    cases action <;> simp [CallMemoryIterations.indexed, List.zipIdx_cons, event]
    all_goals simpa only [CallMemoryIterations.indexed, Nat.add_assoc] using ih (first + 1)

theorem sorted_indexed (env : String → Nat) (base : Nat) (actions : List Action) :
    StableSort.byTimeRank (Event.time env) Event.rank
      (CallMemoryIterations.indexed base actions) =
      (events env actions).map (event (base + ·)) := by
  rw [← Nat.add_zero base, indexed, Nat.add_zero]
  change StableSort.byTimeRank _ _ ((unsorted actions).map _) = _
  simp only [events, StableSort.byTimeRank_eq]
  symm
  apply List.map_insertionSort
  intro a _ b _
  simp only [event_time, event_rank]

#verify_clean transition
#verify_clean step
#verify_clean run
#verify_clean indexed
#verify_clean sorted_indexed

end FormalRV.QParamSpecSys.CallMemoryIds
