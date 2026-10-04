import FormalRV.QParamSpecSys.Execution.LifetimeInterleaving

/-! Construct an occurrence-preserving chronological interleaving from two local schedules.
Equal timestamps retain the left schedule's priority. No instruction is dropped or duplicated.
-/
namespace FormalRV.QParamSpecSys.ChronologicalMerge
open FormalRV.System.SysProg LifetimeInterleaving
set_option autoImplicit false

def merge (env : String → Nat) (left right : List SysOp) : List SysOp :=
  List.merge left right (fun a b ↦ decide (a.startAt.toNs env ≤ b.startAt.toNs env))

private theorem left_only (ops : List SysOp) : Weave ops [] ops := by
  induction ops with
  | nil => exact .nil
  | cons op ops ih => exact .left op ih

private theorem right_only (ops : List SysOp) : Weave [] ops ops := by
  induction ops with
  | nil => exact .nil
  | cons op ops ih => exact .right op ih

/-- The merge preserves every occurrence and each local schedule's instruction order. -/
theorem weave (env : String → Nat) (left right : List SysOp) :
    Weave left right (merge env left right) := by
  unfold merge
  induction left generalizing right with
  | nil => simpa using right_only right
  | cons a left ih =>
    induction right with
    | nil => simpa using left_only (a :: left)
    | cons b right jh =>
      by_cases order : a.startAt.toNs env ≤ b.startAt.toNs env
      · rw [List.cons_merge_cons_pos _ _ _ (by simpa using order)]
        exact .left a (ih (b :: right))
      · rw [List.cons_merge_cons_neg _ _ _ (by simpa using order)]
        exact .right b jh

/-- Two chronological local schedules produce a chronological merged schedule. -/
theorem ordered (env : String → Nat) (left right : List SysOp) (clock : Nat)
    (leftOrder : chronological env left clock) (rightOrder : chronological env right clock) :
    chronological env (merge env left right) clock := by
  unfold merge
  induction left generalizing right clock with
  | nil => simpa using rightOrder
  | cons a left ih =>
    induction right generalizing clock with
    | nil => simpa using leftOrder
    | cons b right jh =>
      by_cases order : a.startAt.toNs env ≤ b.startAt.toNs env
      · rw [List.cons_merge_cons_pos _ _ _ (by simpa using order)]
        exact ⟨leftOrder.1, ih _ _ leftOrder.2 ⟨order, rightOrder.2⟩⟩
      · rw [List.cons_merge_cons_neg _ _ _ (by simpa using order)]
        exact ⟨rightOrder.1, jh _ ⟨Nat.le_of_lt (Nat.lt_of_not_ge order), leftOrder.2⟩
          rightOrder.2⟩

#verify_clean weave
#verify_clean ordered
end FormalRV.QParamSpecSys.ChronologicalMerge
