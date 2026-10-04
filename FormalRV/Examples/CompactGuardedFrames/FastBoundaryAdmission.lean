import FormalRV.Examples.CompactGuardedFrames.FastBoundaryMemory
import FormalRV.QParamSpecSys.CallContracts.ReservationComposition

/-! Admit the actual named parallel blocks at all six service axes and their opaque qubit
boundaries. Each row reserves two full local profiles; rows reuse capacity only after both
calls return. Private identities change between rows, and the saved memory family handles them.
-/
namespace FormalRV.Examples.CompactGuardedFrames.FastBoundaryAdmission
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open GuardedBoundaryAssembly GuardedCallInterface GadgetServices ReservationAdmission
open Materialize
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem actions (n : Nat) (choices : Nat → Bool × Bool) :
    (NamedCaller.block .fast n choices).actions =
      CallMemoryIterations.actions
        (ClosedCallMemoryFamilies.body CellResources.env (fun i ↦ i * 3500)
          FastBoundaryMemory.actions) n := by
  change (NamedCaller.entries .fast n choices).map Entry.action = _
  simp only [NamedCaller.entries, CallMemoryIterations.actions, List.map_flatMap]
  apply congrArg (fun body : Nat → List CallMemory.Action ↦ (List.range n).flatMap body)
  funext i
  change [CallMemory.Action.call
    (NamedCell.implementation n 0 (2 * i) (i * 3500) (choices i).1).summary,
    CallMemory.Action.call
      (NamedCell.implementation n 1 (2 * i + 1) (i * 3500) (choices i).2).summary] = _
  rw [NamedCell.returned n 0 (2 * i) (i * 3500) (choices i).1,
    NamedCell.returned n 1 (2 * i + 1) (i * 3500) (choices i).2]
  simp [ClosedCallMemoryFamilies.body, FastBoundaryMemory.actions, CallMemoryClock.action,
    FastBoundaryMemory.left, FastBoundaryMemory.right, Interface.summary,
    CellResources.interface, CellResources.window, ClockTranslation.frameSummary, Nat.add_comm]

def children (n : Nat) (choices : Nat → Bool × Bool) (i : Nat) :=
  (NamedCaller.rowEntries .fast n i (choices i)).map Entry.group

theorem local_services (n : Nat) (choices : Nat → Bool × Bool) (i : Nat) :
    parentFits (children n choices i) (Services.window .fast i 1) = true := by
  apply SymbolicCallContract.parentFits_of_bound
  · simp [Services.window, SourceSSA.period, Nat.add_mul]
  · intro group member
    rcases List.mem_cons.mp member with rfl | member
    · simp [Entry.group, Implementation.group, CellResources.interface, CellResources.window,
        Services.window, SourceSSA.period, Nat.add_mul]
    · obtain rfl := List.mem_singleton.mp member
      simp [Entry.group, Implementation.group, CellResources.interface, CellResources.window,
        Services.window, SourceSSA.period, SourceSSA.delay, Nat.add_mul]
  · intro axis time
    apply (load_le_sum_profiles (children n choices i) axis time).trans
    cases axis <;>
      simp [children, NamedCaller.rowEntries, Entry.group, Implementation.group,
        CellResources.interface, CellResources.window, Services.window, Services.profile,
        CellResources.profile, Profile.capacity]

theorem services (n : Nat) (choices : Nat → Bool × Bool) :
    parentFits (NamedCaller.block .fast n choices).groups (Services.window .fast 0 n) = true := by
  let parents := fun i ↦ composed (children n choices i) (Services.window .fast i 1)
    (local_services n choices i)
  have outer := GuardedCallContracts.consecutive_reservations (fun i ↦ i * 3500)
    (fun _ _ h ↦ Nat.mul_le_mul_right _ h) (Services.profile .fast) n
    ((List.range n).map parents) (by
      simp only [List.map_map, Function.comp_def, parents, composed, composeWithin, compose]
      rfl)
  have flattened := ReservationComposition.parentFits_flattened (children n choices)
    (fun i ↦ Services.window .fast i 1) (local_services n choices) (List.range n)
    (Services.window .fast 0 n) (by
      simpa only [Services.window, SourceSSA.period, if_pos rfl, Nat.zero_add] using outer)
  change parentFits ((NamedCaller.entries .fast n choices).map Entry.group) _ = true
  rw [NamedCaller.entries, List.map_flatMap]
  exact flattened

theorem memory (n : Nat) (choices : Nat → Bool × Bool) :
    ∃ checked : CallMemory.Certificate CellResources.timing (SourceSSA.scope n)
        (NamedCaller.block .fast n choices).actions (VerifiedResources.dataInputs 2),
      checked.final.peak ≤ 4 := by
  obtain ⟨saved, returned⟩ := FastBoundaryMemory.every_count n
  have closed : ClosedOperationEnvironment.actionsClosed
      (CallMemoryIterations.actions
        (ClosedCallMemoryFamilies.body CellResources.env (fun i ↦ i * 3500)
          FastBoundaryMemory.actions) n) = true := by
    simp [ClosedOperationEnvironment.actionsClosed, CallMemoryIterations.actions,
      ClosedCallMemoryFamilies.body, FastBoundaryMemory.actions, CallMemoryClock.action]
  have moved : ∃ checked : CallMemory.Certificate CellResources.timing (SourceSSA.scope n)
      (CallMemoryIterations.actions
        (ClosedCallMemoryFamilies.body CellResources.env (fun i ↦ i * 3500)
          FastBoundaryMemory.actions) n) (VerifiedResources.dataInputs 2),
      checked.final.peak ≤ 4 :=
    ⟨ClosedOperationEnvironment.memory CellResources.env (SourceSSA.scope n) saved closed,
      returned.peak⟩
  rw [← actions n choices] at moved
  exact moved

theorem admission (n : Nat) (choices : Nat → Bool × Bool) :
    ∃ checked : Admission (NamedCaller.block .fast n choices) (VerifiedResources.dataInputs 2)
        (Specifications.supply .fast) 4 (3500 * n), checked.memory.final.peak ≤ 4 := by
  obtain ⟨memory, peak⟩ := memory n choices
  have parent := parentFits_sound (services n choices)
  refine ⟨⟨memory, peak, by decide +kernel, ?_, ?_⟩, peak⟩
  · apply SymbolicCallContract.fits_of_bound
    intro axis time
    apply (parent.2.2 axis time).trans
    unfold Reservation.load
    split
    · exact Services.machine_profile .fast axis
    · exact Nat.zero_le _
  · apply List.all_eq_true.mpr
    intro group member
    apply decide_eq_true
    simpa [Services.window, SourceSSA.period, Nat.mul_comm] using (parent.2.1 group member).2

#verify_clean actions
#verify_clean local_services
#verify_clean services
#verify_clean memory
#verify_clean admission
end FormalRV.Examples.CompactGuardedFrames.FastBoundaryAdmission
