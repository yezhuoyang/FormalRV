import FormalRV.QParamSpecSys.Instrument.SystemInstrumentOutcomes
import FormalRV.QParamSpecSys.Materialize.IndexedCommutation

/-! The existing indexed scheduling rule applied to branch-sensitive execution. Every original
operation ID is retained. Only inverted pairs require a full-outcome commutation proof.
Successful leaves are essential: reordering failing branches can change the first error. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentScheduled

set_option autoImplicit false

open FormalRV.System.SysProg FormalRV.QParamPPM.Instrument SystemInstrument
open SystemInstrumentSequence SystemInstrumentOutcomes

variable {α : Type*}

theorem singleton_run (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (op : SysOp) (state : State α) :
    run leaf calls env offset (Materialize.asProgram [op]) state = leaf env offset op state := by
  cases h : leaf env offset op state <;>
    simp [Materialize.asProgram, run, follow, h, collect_pure]

theorem program_fold (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (ops : List SysOp) (leaves : ∀ op ∈ ops, Succeeds (leaf env offset op)) (state : State α) :
    run leaf calls env offset (Materialize.asProgram ops) state =
      ops.foldl (fun result op ↦ follow result (leaf env offset op)) (.ok [state]) := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs op ih =>
    have hx : ∀ q ∈ xs, Succeeds (leaf env offset q) :=
      fun q member ↦ leaves q (List.mem_append_left _ member)
    rw [program_append leaf calls env offset xs [op] hx, ih hx]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    funext next
    exact singleton_run leaf calls env offset op next

theorem unordered_fold {I : Type*} (steps : I → Step α) (success : ∀ i, Succeeds (steps i))
    (ids : List I) (result : Result α) :
    unordered (ids.foldl (fun result i ↦ follow result (steps i)) result) =
      ids.foldl (fun result i ↦ advance (steps i) (success i) result) (unordered result) := by
  induction ids generalizing result with
  | nil => rfl
  | cons i ids ih => simp only [List.foldl_cons, ih, unordered_follow (steps i) (success i)]

theorem selected_fold {env : Environment} {raw : List SysOp}
    (leaf : Leaf α) (calls : Calls α) (offset : Nat) (order : List (Fin raw.length))
    (success : ∀ i : Fin raw.length, Succeeds (leaf env offset (raw.get i))) (state : State α) :
    unordered (run leaf calls env offset (Materialize.asProgram (IndexedSchedule.select raw order))
      state) =
    order.foldl (fun result i ↦ advance (leaf env offset (raw.get i)) (success i) result)
      (.ok {state}) := by
  rw [program_fold]
  · simp only [IndexedSchedule.select, List.foldl_map]
    exact unordered_fold (fun i ↦ leaf env offset (raw.get i)) success order (.ok [state])
  · intro op member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact success i

/-- This compares the actual two executions, up to permutation of complete outcome states. -/
theorem scheduled {env : Environment} {raw : List SysOp}
    (leaf : Leaf α) (calls : Calls α) (offset : Nat) (schedule : IndexedSchedule.Witness env raw)
    (success : ∀ i : Fin raw.length, Succeeds (leaf env offset (raw.get i)))
    (commutes : ∀ i j, i.val < j.val →
      (schedule.position j).val < (schedule.position i).val →
      SystemInstrumentOutcomes.Commutes (leaf env offset (raw.get i))
        (leaf env offset (raw.get j))) (state : State α) :
    unordered (run leaf calls env offset
      (Materialize.asProgram (IndexedSchedule.select raw schedule.order)) state) =
    unordered (run leaf calls env offset (Materialize.asProgram raw) state) := by
  have h := IndexedCommutation.fold_eq_of_inversion_commute schedule
    (fun i ↦ advance (leaf env offset (raw.get i)) (success i))
    (fun i j before reversed ↦ advance_commute _ _ (success i) (success j)
      (commutes i j before reversed)) (.ok {state})
  rw [← selected_fold leaf calls offset schedule.order success state,
    ← selected_fold leaf calls offset (List.finRange raw.length) success state] at h
  simpa only [IndexedSchedule.select, List.map_get_finRange] using h

#verify_clean singleton_run
#verify_clean program_fold
#verify_clean unordered_fold
#verify_clean selected_fold
#verify_clean scheduled

end FormalRV.QParamSpecSys.SystemInstrumentScheduled
