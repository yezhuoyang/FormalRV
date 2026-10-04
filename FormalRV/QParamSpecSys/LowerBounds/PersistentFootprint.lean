import FormalRV.QParamSpecSys.CallMemory.CallBorrowedPreservation
import FormalRV.QParamSpecSys.LowerBounds.CausalLowerBounds

/-! Scheduling-independent storage floors include persistent inputs and an instruction's
simultaneously occupied operands/workspace. Releases later in the program cannot erase this peak.
-/
namespace FormalRV.QParamSpecSys.PersistentFootprint
open FormalRV.System.SysProg Lifetimes CausalLowerBounds CallBorrowedPreservation
set_option autoImplicit false

theorem step_occupied {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp}
    (accepted : step timing env before op = some after) :
    occupied env op ⊆ after.live.map Lease.key := by
  intro key member
  rcases List.mem_append.mp member with opening | used
  · rw [step_eq_advance accepted, advance_live_keys]
    exact List.mem_append_right _ opening
  · obtain ⟨lease, present, equal, _⟩ :=
      step_owned_ready accepted (List.mem_append_left _ used)
    apply step_preserves_key accepted (List.mem_map.mpr ⟨lease, present, equal⟩)
    cases kind : op.kind <;> simp_all [usedKeys, releasedKeys]

/-- The chosen instruction needs its occupied footprint in addition to unreleased inputs. -/
theorem run_floor {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {ops : List SysOp} (permanent : List Key) {target : SysOp}
    (accepted : run timing env ops before = some after)
    (present : permanent ⊆ before.live.map Lease.key)
    (notReleased : ∀ op ∈ ops, ∀ key ∈ permanent, key ∉ releasedKeys env op)
    (member : target ∈ ops) (distinct : (permanent ++ occupied env target).Nodup) :
    (permanent ++ occupied env target).length ≤ after.peak := by
  induction ops generalizing before with
  | nil => simp at member
  | cons op ops ih =>
    obtain ⟨next, stepped, rest⟩ := Option.bind_eq_some_iff.mp accepted
    have retained : permanent ⊆ next.live.map Lease.key :=
      fun key held ↦ step_preserves_key stepped (present held) (notReleased op (by simp) key held)
    rcases List.mem_cons.mp member with equal | later
    · subst op
      have subset : permanent ++ occupied env target ⊆ next.live.map Lease.key := by
        intro key held
        rcases List.mem_append.mp held with kept | active
        · exact retained kept
        · exact step_occupied stepped active
      have counted := (List.subperm_of_subset distinct subset).length_le
      simp only [List.length_map] at counted
      exact counted.trans ((step_live_le_peak stepped).trans (run_peak_mono rest))
    · exact ih rest retained (fun op held ↦ notReleased op (by simp [held])) later

/-- Every independently admitted retiming pays the same persistent-plus-workspace floor. -/
theorem every_schedule_floor {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {dataWidth : Nat} {body : SysProg} {original : List SysOp} (permanent : List Key)
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth body)
    (same : ProgramResourceBounds.SameInstructions original candidate.ops)
    (inputs : permanent ⊆ VerifiedResources.dataInputs dataWidth)
    (notReleased : ∀ op ∈ original, ∀ key ∈ permanent, key ∉ releasedKeys env op)
    (target : SysOp) (member : target ∈ original)
    (distinct : (permanent ++ occupied env target).Nodup) :
    (permanent ++ occupied env target).length ≤ candidate.ledger.peak := by
  have targetPresent := same.mem_iff.mpr
    (List.mem_map.mpr ⟨target, member, rfl⟩)
  obtain ⟨actual, actualMember, equal⟩ := List.mem_map.mp targetPresent
  have footprint : occupied env actual = occupied env target := by
    simpa [ProgramResourceBounds.withoutStart, occupied, allocationKeys, workspaceKeys, usedKeys]
      using congrArg (occupied env) equal
  rw [← footprint] at distinct ⊢
  apply run_floor permanent candidate.lifetime _ _ actualMember distinct
  · simpa [initial, List.map_map, Function.comp_def] using inputs
  · intro op held key kept
    obtain ⟨source, sourceMember, sameOp⟩ := List.mem_map.mp
      (same.mem_iff.mp (List.mem_map.mpr ⟨op, held, rfl⟩))
    have releases : releasedKeys env source = releasedKeys env op := by
      simpa [ProgramResourceBounds.withoutStart, releasedKeys] using
        congrArg (releasedKeys env) sameOp
    rw [← releases]
    exact notReleased source sourceMember key kept

#verify_clean step_occupied
#verify_clean run_floor
#verify_clean every_schedule_floor
end FormalRV.QParamSpecSys.PersistentFootprint
