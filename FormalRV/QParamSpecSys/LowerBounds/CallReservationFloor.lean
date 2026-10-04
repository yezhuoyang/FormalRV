import FormalRV.QParamSpecSys.CallMemory.CallMemory

/-! An admitted call reserves its distinct borrowed ports plus its private slots.
This lower bound concerns the reservation execution, not all physical schedules.
It lets a composite gadget seal its peak using one child interface witness. -/
namespace FormalRV.QParamSpecSys.CallReservationFloor
open FormalRV.System.SysProg Lifetimes CallMemory
set_option autoImplicit false

theorem entered {timing : SysParams} {env : String → Nat} {before after : State}
    {id : Nat} {summary : Summary}
    (ran : step timing env before (.enter id summary) = some after) :
    summary.borrowed.length + summary.privateSlots ≤ after.peak := by
  obtain ⟨pair, transition, result⟩ := Option.bind_eq_some_iff.mp ran
  simp only [CallMemory.transition] at transition
  split at transition
  · rename_i valid
    have healthy := valid
    simp only [Bool.and_eq_true] at healthy
    have distinct : summary.borrowed.Nodup := by
      have summaryValid := healthy.1.1.1.1.1
      simp only [Summary.valid, Bool.and_eq_true, unique, decide_eq_true_eq] at summaryValid
      exact summaryValid.1.1.1.1.1.2
    have subset : summary.borrowed ⊆ before.outside.live.map Lease.key := by
      intro key member
      have available := List.all_eq_true.mp healthy.1.1.2 key member
      obtain ⟨lease, present, ready⟩ := List.any_eq_true.mp available
      exact List.mem_map.mpr ⟨lease, present,
        by simpa using (Bool.and_eq_true_iff.mp ready).1⟩
    have card := Finset.card_le_card (show summary.borrowed.toFinset ⊆
      (before.outside.live.map Lease.key).toFinset by
        intro key member; exact List.mem_toFinset.mpr (subset (List.mem_toFinset.mp member)))
    rw [List.toFinset_card_of_nodup distinct] at card
    have size : summary.borrowed.length ≤ before.outside.live.length :=
      card.trans (by simpa only [List.length_map] using
        List.toFinset_card_le (l := before.outside.live.map Lease.key))
    cases Option.some.inj transition
    cases Option.some.inj result
    apply le_trans (b := before.outside.live.length +
      ((before.frames ++ [(id, summary)]).map (fun frame ↦ frame.2.privateSlots)).sum)
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · simpa only [demand, List.length_map] using
        (Nat.le_max_right before.peak (before.outside.live.length +
          ((before.frames ++ [(id, summary)]).map (fun frame ↦ frame.2.privateSlots)).sum))
  · contradiction

theorem in_run {timing : SysParams} {env : String → Nat} {before after : State}
    {events : List Event} {id : Nat} {summary : Summary}
    (ran : run timing env events before = some after)
    (member : Event.enter id summary ∈ events) :
    summary.borrowed.length + summary.privateSlots ≤ after.peak := by
  induction events generalizing before with
  | nil => cases member
  | cons event rest ih =>
    obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp ran
    rcases List.mem_cons.mp member with rfl | later
    · exact (entered first).trans (run_peak_mono tail)
    · exact ih tail later

#verify_clean entered
#verify_clean in_run

theorem action {timing : SysParams} {env : String → Nat} {actions : List Action}
    {inputs : List Key} (saved : Certificate timing env actions inputs) {summary : Summary}
    (member : Action.call summary ∈ actions) :
    summary.borrowed.length + summary.privateSlots ≤ saved.final.peak := by
  have zipped : Action.call summary ∈ actions.zipIdx.map Prod.fst := by simpa using member
  obtain ⟨pair, present, same⟩ := List.mem_map.mp zipped
  apply in_run saved.executed (id := pair.2)
  apply (events_perm env actions).mem_iff.mpr
  apply List.mem_flatMap.mpr
  refine ⟨pair, present, ?_⟩
  rcases pair with ⟨item, index⟩
  change item = Action.call summary at same
  subst item
  simp

#verify_clean action
end FormalRV.QParamSpecSys.CallReservationFloor
