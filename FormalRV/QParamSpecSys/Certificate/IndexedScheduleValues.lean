import FormalRV.QParamSpecSys.Certificate.ScheduledResources

/-!
Exact natural-ID observations of the existing indexed schedule. These equations remove
dependent Fin casts before finite checking of an externally parsed trace. They neither alter
the selected operations nor add another scheduler or resource checker.
-/

namespace FormalRV.QParamSpecSys.IndexedScheduleValues

open FormalRV.System.SysProg IndexedSchedule ScheduledResources

theorem select_values (raw : List SysOp) (ids : List (Fin raw.length)) :
    select raw ids = (ids.map Fin.val).filterMap (fun i ↦ raw[i]?) := by
  simp only [select, List.filterMap_map]
  symm
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro i _
  exact List.getElem?_eq_getElem i.isLt

theorem stream_values (raw : List SysOp) (ids : List (Fin raw.length))
    (keep : SysOp → Bool) :
    (projectIds (fun i ↦ keep (raw.get i)) ids).map Fin.val =
      (ids.map Fin.val).filter (fun i ↦ (raw[i]?).any keep) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
      simp only [projectIds, List.filter_cons, List.map_cons, List.getElem?_eq_getElem i.isLt,
        Option.any_some]
      by_cases accepted : keep raw[i.val] = true
      · simp [accepted, ← ih, projectIds]
      · simp [accepted, ← ih, projectIds]

theorem stream_eq_iff (raw : List SysOp) (left right : List (Fin raw.length))
    (keep : SysOp → Bool) :
    projectIds (fun i ↦ keep (raw.get i)) left =
        projectIds (fun i ↦ keep (raw.get i)) right ↔
      (left.map Fin.val).filter (fun i ↦ (raw[i]?).any keep) =
        (right.map Fin.val).filter (fun i ↦ (raw[i]?).any keep) := by
  rw [← stream_values raw left keep, ← stream_values raw right keep]
  exact ⟨congrArg (List.map Fin.val),
    fun same ↦ (List.map_injective_iff.mpr Fin.val_injective) same⟩

/-- This is an equation for the unchanged Boolean check, using the same actual footprints. -/
theorem preserves_values (env : String → Nat) (raw : List SysOp) (w : Witness env raw) :
    preservesNamedOrder env raw w = (
      ((raw.flatMap (quantumKeys env)).all (fun key ↦
        (w.order.map Fin.val).filter (fun i ↦ (raw[i]?).any
          (fun op ↦ (quantumKeys env op).contains key)) ==
        (List.range raw.length).filter (fun i ↦ (raw[i]?).any
          (fun op ↦ (quantumKeys env op).contains key)))) &&
      ((raw.flatMap (recordKeys env)).all (fun key ↦
        (w.order.map Fin.val).filter (fun i ↦ (raw[i]?).any
          (fun op ↦ (recordKeys env op).contains key)) ==
        (List.range raw.length).filter (fun i ↦ (raw[i]?).any
          (fun op ↦ (recordKeys env op).contains key))))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [preservesNamedOrder, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  apply and_congr
  · apply forall_congr'
    intro key
    apply forall_congr'
    intro _
    simpa only [List.map_coe_finRange_eq_range] using
      stream_eq_iff raw w.order (List.finRange raw.length)
        (fun op ↦ (quantumKeys env op).contains key)
  · apply forall_congr'
    intro key
    apply forall_congr'
    intro _
    simpa only [List.map_coe_finRange_eq_range] using
      stream_eq_iff raw w.order (List.finRange raw.length)
        (fun op ↦ (recordKeys env op).contains key)

theorem read_success (env : String → Nat) (raw : List SysOp) (order : List Nat)
    (ids : List (Fin raw.length)) (converted : indexIds raw.length order = some ids)
    (complete : ids.Perm (List.finRange raw.length))
    (chronological : (select raw ids).Pairwise
      (fun a b ↦ Time.toNs env a.startAt ≤ Time.toNs env b.startAt)) :
    (IndexedSchedule.read env raw order).isSome = true := by
  simp [IndexedSchedule.read, converted, complete, chronological]

#verify_clean select_values
#verify_clean stream_values
#verify_clean stream_eq_iff
#verify_clean preserves_values
#verify_clean read_success

end FormalRV.QParamSpecSys.IndexedScheduleValues
