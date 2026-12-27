import FormalRV.QParamSpecSys.CallLeases.CallLeaseRefinement

/-!
# Active-call separation from the admission trace

This module derives active-call separation from the canonical admission trace. `Separated` states the
invariant; `initial_separated`, `step_separated`, `run_separated` and `prefix_separated` show that it
holds initially and is preserved, using `advance_separate`, `enter_conditions` and `leave_conditions`.
-/
namespace FormalRV.QParamSpecSys.CallMemorySeparation
open FormalRV.System.SysProg Lifetimes CallMemory
set_option autoImplicit false

structure Separated (state : CallMemory.State) : Prop where
  ids : (state.frames.map Prod.fst).Nodup
  valid : ∀ frame ∈ state.frames, frame.2.valid = true
  footprints : ∀ a ∈ state.frames, ∀ b ∈ state.frames, a.1 ≠ b.1 →
    List.Disjoint a.2.footprint b.2.footprint
  privateOutside : ∀ frame ∈ state.frames,
    List.Disjoint frame.2.privateKeys (state.outside.live.map Lease.key)
  outsideUnique : (state.outside.live.map Lease.key).Nodup

theorem initial_separated (inputs : List Key) (unique : inputs.Nodup) :
    Separated (CallMemory.initial inputs) := by
  refine ⟨by simp [CallMemory.initial], ?_, ?_, ?_, ?_⟩
  · simp [CallMemory.initial]
  · simp [CallMemory.initial]
  · simp [CallMemory.initial]
  · simpa [CallMemory.initial, Lifetimes.initial, List.map_map, Function.comp_def] using! unique

theorem unprotected_disjoint {state : CallMemory.State} {keys : List Key}
    (checked : unprotected state keys = true) :
    ∀ frame ∈ state.frames, List.Disjoint keys frame.2.footprint := by
  intro frame member key inKeys inFoot
  have absent := List.all_eq_true.mp (List.all_eq_true.mp checked frame member) key inKeys
  simp [inFoot] at absent

theorem valid_output_keys {summary : Summary} (valid : summary.valid = true) :
    (summary.outputs.map Lease.key).Nodup ∧
      summary.outputs.map Lease.key ⊆ summary.privateKeys := by
  simp only [Summary.valid, Bool.and_eq_true] at valid
  refine ⟨of_decide_eq_true valid.1.1.2, ?_⟩
  intro key member
  obtain ⟨lease, member, equal⟩ := List.mem_map.mp member
  have checked := List.all_eq_true.mp valid.1.2 lease member
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at checked
  exact equal ▸ checked.1

theorem advance_separate {timing : SysParams} {env : String → Nat}
    {state : Ledger} {op : SysOp} {keys : List Key}
    (outside : List.Disjoint keys (state.live.map Lease.key))
    (untouched : List.Disjoint keys (LifetimeFrame.touched env op)) :
    List.Disjoint keys ((Lifetimes.advance timing env state op).live.map Lease.key) := by
  intro key member live
  rw [advance_live_keys] at live
  rcases List.mem_append.mp live with old | opened
  · exact outside member (List.mem_filter.mp old).1
  · exact untouched member (List.mem_append_left _ (List.mem_append_left _ opened))

/-- A caller primitive cannot even name any identity in an active gadget's full footprint. -/
theorem primitive_unprotected {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {op : SysOp}
    (accepted : CallMemory.step timing env before (.primitive op) = some after) :
    unprotected before (LifetimeFrame.touched env op) = true ∧
      Lifetimes.step timing env before.outside op = some after.outside ∧
      after.frames = before.frames := by
  obtain ⟨pair, changed, result⟩ := Option.bind_eq_some_iff.mp accepted
  simp only [CallMemory.transition] at changed
  split at changed
  · contradiction
  · rename_i untouched
    obtain ⟨ledger, ran, paired⟩ := Option.bind_eq_some_iff.mp changed
    cases Option.some.inj paired
    cases Option.some.inj result
    exact ⟨by simpa using! untouched, ran, rfl⟩

theorem enter_conditions {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {id : Nat} {summary : Summary}
    (accepted : CallMemory.step timing env before (.enter id summary) = some after) :
    summary.valid = true ∧ unprotected before summary.footprint = true ∧
      List.Disjoint summary.privateKeys (before.outside.live.map Lease.key) := by
  obtain ⟨pair, changed, result⟩ := Option.bind_eq_some_iff.mp accepted
  simp only [CallMemory.transition] at changed
  split at changed
  · rename_i checked
    simp only [Bool.and_eq_true] at checked
    refine ⟨checked.1.1.1.1.1, checked.2, ?_⟩
    intro key member live
    have absent := List.all_eq_true.mp checked.1.2 key member
    obtain ⟨lease, member, equal⟩ := List.mem_map.mp live
    have found : before.outside.live.any (fun lease ↦ lease.key == key) = true :=
      List.any_eq_true.mpr ⟨lease, member, by simp [equal]⟩
    simp [found] at absent
  · contradiction

theorem leave_conditions {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {id : Nat} {summary : Summary}
    (accepted : CallMemory.step timing env before (.leave id summary) = some after) :
    (id, summary) ∈ before.frames ∧
      List.Disjoint (before.outside.live.map Lease.key) (summary.outputs.map Lease.key) := by
  obtain ⟨pair, changed, result⟩ := Option.bind_eq_some_iff.mp accepted
  simp only [CallMemory.transition] at changed
  split at changed
  · rename_i checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨frame, member, equal⟩ := List.any_eq_true.mp checked.1.1.1
    refine ⟨of_decide_eq_true equal ▸ member, ?_⟩
    intro key live output
    obtain ⟨lease, member, equal⟩ := List.mem_map.mp live
    obtain ⟨out, outMember, outEqual⟩ := List.mem_map.mp output
    have absent := List.all_eq_true.mp checked.2 out outMember
    have found : before.outside.live.any (fun lease ↦ lease.key == out.key) = true :=
      List.any_eq_true.mpr ⟨lease, member, by simp [equal, outEqual]⟩
    simp [found] at absent
  · contradiction

theorem step_separated {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {event : Event}
    (incoming : Separated before)
    (accepted : CallMemory.step timing env before event = some after) : Separated after := by
  have ids := CallMemoryReturn.step_ids_unique incoming.ids accepted
  cases event with
  | primitive op =>
    obtain ⟨untouched, ran, frames⟩ := primitive_unprotected accepted
    refine ⟨ids, ?_, ?_, ?_, Lifetimes.step_unique incoming.outsideUnique ran⟩
    · simpa only [frames] using! incoming.valid
    · simpa only [frames] using! incoming.footprints
    · intro frame member
      rw [frames] at member
      rw [Lifetimes.step_eq_advance ran]
      apply advance_separate (incoming.privateOutside frame member)
      intro key privateMember touched
      exact unprotected_disjoint untouched frame member touched
        (List.mem_append_right _ privateMember)
  | enter id summary =>
    obtain ⟨valid, untouched, outside⟩ := enter_conditions accepted
    have shape := CallEntryReadiness.entry_shape accepted
    have keys : after.outside.live.map Lease.key = before.outside.live.map Lease.key := by
      rw [shape.1]
      simp only [List.map_map, Function.comp_def, apply_ite, ite_self]
    refine ⟨ids, ?_, ?_, ?_, keys ▸ incoming.outsideUnique⟩
    · intro frame member
      rw [shape.2.1] at member
      rcases List.mem_append.mp member with old | added
      · exact incoming.valid frame old
      · have equal : frame = (id, summary) := by simpa using! added
        simpa [equal] using! valid
    · intro a ha b hb different
      rw [shape.2.1] at ha hb
      rcases List.mem_append.mp ha with oldA | newA <;>
        rcases List.mem_append.mp hb with oldB | newB
      · exact incoming.footprints a oldA b oldB different
      · have equal : b = (id, summary) := by simpa using! newB
        subst b
        exact (unprotected_disjoint untouched a oldA).symm
      · have equal : a = (id, summary) := by simpa using! newA
        subst a
        exact unprotected_disjoint untouched b oldB
      · have ea : a = (id, summary) := by simpa using! newA
        have eb : b = (id, summary) := by simpa using! newB
        exact False.elim (different (by simp [ea, eb]))
    · intro frame member
      rw [keys]
      rw [shape.2.1] at member
      rcases List.mem_append.mp member with old | added
      · exact incoming.privateOutside frame old
      · have equal : frame = (id, summary) := by simpa using! added
        simpa [equal] using! outside
  | leave id summary =>
    obtain ⟨present, outputsFresh⟩ := leave_conditions accepted
    have shape := CallMemoryReturn.leave_shape accepted
    have outputs := valid_output_keys (incoming.valid (id, summary) present)
    have keys : after.outside.live.map Lease.key =
        before.outside.live.map Lease.key ++ summary.outputs.map Lease.key := by
      rw [shape.1]
      simp only [List.map_append, List.map_map, Function.comp_def]
    refine ⟨ids, ?_, ?_, ?_, ?_⟩
    · intro frame member
      rw [shape.2.1] at member
      exact incoming.valid frame (List.mem_filter.mp member).1
    · intro a ha b hb different
      rw [shape.2.1] at ha hb
      exact incoming.footprints a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 different
    · intro frame member key privateMember live
      rw [shape.2.1] at member
      obtain ⟨old, notId⟩ := List.mem_filter.mp member
      have different : frame.1 ≠ id := by simpa using! notId
      rw [keys] at live
      rcases List.mem_append.mp live with oldLive | returned
      · exact incoming.privateOutside frame old privateMember oldLive
      · exact incoming.footprints frame old (id, summary) present different
          (List.mem_append_right _ privateMember) (List.mem_append_right _ (outputs.2 returned))
    · rw [keys]
      exact List.nodup_append.mpr ⟨incoming.outsideUnique, outputs.1, by
        intro a ha b hb equal
        subst b
        exact outputsFresh ha hb⟩

theorem run_separated {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {events : List Event}
    (incoming : Separated before)
    (accepted : CallMemory.run timing env events before = some after) : Separated after := by
  induction events generalizing before with
  | nil => cases Option.some.inj accepted; exact incoming
  | cons event rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
    exact ih (step_separated incoming first) tail

/-- Admission constructs a separated state at every prefix, without assuming prefix execution. -/
theorem prefix_separated {timing : SysParams} {env : String → Nat}
    {actions : List Action} {inputs : List Key}
    (certificate : CallMemory.Certificate timing env actions inputs)
    {front rest : List Event} (partition : events env actions = front ++ rest) :
    ∃ middle, CallMemory.run timing env front (CallMemory.initial inputs) = some middle ∧
      Separated middle ∧ demand middle ≤ certificate.final.peak := by
  obtain ⟨middle, ran, bound⟩ := certificate.prefix_exists partition
  exact ⟨middle, ran, run_separated (initial_separated inputs
    (of_decide_eq_true certificate.uniqueInputs)) ran, bound⟩

#verify_clean initial_separated
#verify_clean unprotected_disjoint
#verify_clean valid_output_keys
#verify_clean advance_separate
#verify_clean primitive_unprotected
#verify_clean enter_conditions
#verify_clean leave_conditions
#verify_clean step_separated
#verify_clean run_separated
#verify_clean prefix_separated
end FormalRV.QParamSpecSys.CallMemorySeparation
