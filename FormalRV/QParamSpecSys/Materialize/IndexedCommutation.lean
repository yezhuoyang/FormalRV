import FormalRV.QParamSpecSys.Materialize.IndexedSchedule

/-!
Permutation of indexed folds needs commutation only for pairs whose relative order reverses.

Actions are supplied by the caller, on immutable original IDs. This module adds no operation
interpreter or physical independence assumption. In particular, chronology and resource legality
do not establish the required commutation of actions. The witness retains the original operations
and their timestamps; this theorem compares the two orders of exactly those IDs.
-/

namespace FormalRV.QParamSpecSys.IndexedCommutation

open FormalRV.System.SysProg

private theorem action_fold_commute {α State : Type*} (action : α → State → State)
    (first : α) (before : List α)
    (commutes : ∀ next ∈ before, Function.Commute (action next) (action first))
    (state : State) :
    action first (before.foldl (fun s i ↦ action i s) state) =
      before.foldl (fun s i ↦ action i s) (action first state) := by
  induction before generalizing state with
  | nil => rfl
  | cons next rest ih =>
      simp only [List.foldl_cons]
      rw [ih (fun other member ↦ commutes other (List.mem_cons_of_mem next member))]
      rw [(commutes next List.mem_cons_self).symm state]

/-- A relation describes the original order; only its reversed pairs need to commute. -/
theorem fold_eq_of_pairwise_reversals {α State : Type*}
    (relation : α → α → Prop) (action : α → State → State)
    {original scheduled : List α} (permutation : scheduled.Perm original)
    (originalOrder : original.Pairwise relation)
    (reversed : scheduled.Pairwise
      (fun left right ↦ relation right left → Function.Commute (action left) (action right)))
    (state : State) :
    scheduled.foldl (fun s i ↦ action i s) state =
      original.foldl (fun s i ↦ action i s) state := by
  induction original generalizing scheduled state with
  | nil =>
      have equal : scheduled = [] := List.perm_nil.mp permutation
      subst scheduled
      rfl
  | cons first rest ih =>
      have member : first ∈ scheduled := permutation.mem_iff.mpr List.mem_cons_self
      obtain ⟨before, after, rfl, absent⟩ := List.eq_append_cons_of_mem member
      have tailPerm : (before ++ after).Perm rest :=
        (List.perm_middle.symm.trans permutation).cons_inv
      obtain ⟨headOrder, tailOrder⟩ := List.pairwise_cons.mp originalOrder
      have cross := (List.pairwise_append.mp reversed).2.2
      have commutes : ∀ next ∈ before, Function.Commute (action next) (action first) := by
        intro next inBefore
        have inOriginal := permutation.mem_iff.mp (List.mem_append_left _ inBefore)
        have inRest : next ∈ rest := by
          rcases List.mem_cons.mp inOriginal with equal | inRest
          · subst next
            exact (absent inBefore).elim
          · exact inRest
        exact cross next inBefore first List.mem_cons_self (headOrder next inRest)
      have deleted : (before ++ after).Sublist (before ++ first :: after) :=
        (List.sublist_cons_self first after).append_left before
      have tailReversed := List.Pairwise.sublist deleted reversed
      have tailEqual := ih tailPerm tailOrder tailReversed (action first state)
      simpa only [List.foldl_append, List.foldl_cons,
        action_fold_commute action first before commutes state] using tailEqual

/-- The only semantic obligation is commutation for original IDs inverted by this schedule. -/
theorem fold_eq_of_inversion_commute {env : String → Nat} {raw : List SysOp}
    {State : Type*} (schedule : IndexedSchedule.Witness env raw)
    (action : Fin raw.length → State → State)
    (commutes : ∀ i j, i.val < j.val →
      (schedule.position j).val < (schedule.position i).val →
      Function.Commute (action i) (action j))
    (state : State) :
    schedule.order.foldl (fun s i ↦ action i s) state =
      (List.finRange raw.length).foldl (fun s i ↦ action i s) state := by
  apply fold_eq_of_pairwise_reversals (fun i j ↦ i.val < j.val) action schedule.complete
    (List.pairwise_lt_finRange raw.length)
  apply List.pairwise_iff_get.mpr
  intro i j earlier originalReversed
  apply (commutes (schedule.order.get j) (schedule.order.get i) originalReversed _).symm
  simpa only [schedule.position_get] using earlier

namespace Controls

private def env : String → Nat := fun _ ↦ 0

private def op : SysOp :=
  { kind := .pauliFrameUpdate, qubits := [], startAt := ⟨.lit 0, .ns⟩ }

private abbrev raw : List SysOp := [op, op, op]

private def swapFirst : IndexedSchedule.Witness env raw where
  order := [1, 0, 2]
  complete := by decide +kernel
  chronological := by decide +kernel

private def swapLast : IndexedSchedule.Witness env raw where
  order := [0, 2, 1]
  complete := by decide +kernel
  chronological := by decide +kernel

-- These abstract actions test the algebraic rule; they do not interpret the dummy operations.
private def action (i : Fin raw.length) : Bool → Bool :=
  if i.val = 2 then fun _ ↦ false else Bool.not

theorem inverted_pair_commutes :
    ∀ i j, i.val < j.val → (swapFirst.position j).val < (swapFirst.position i).val →
      Function.Commute (action i) (action j) := by
  unfold Function.Commute Function.Semiconj
  decide +kernel

/-- Requiring every pair to commute would incorrectly exclude this valid application. -/
theorem preserved_pair_does_not_commute :
    ¬ Function.Commute (action 0) (action 2) := by
  unfold Function.Commute Function.Semiconj
  decide +kernel

theorem permitted_reordering_preserves_fold (state : Bool) :
    swapFirst.order.foldl (fun s i ↦ action i s) state =
      (List.finRange raw.length).foldl (fun s i ↦ action i s) state :=
  fold_eq_of_inversion_commute swapFirst action inverted_pair_commutes state

/-- A chronological complete permutation can still fail the semantic premise. -/
theorem reversed_noncommuting_premise_fails :
    ¬ (∀ i j, i.val < j.val → (swapLast.position j).val < (swapLast.position i).val →
      Function.Commute (action i) (action j)) := by
  unfold Function.Commute Function.Semiconj
  decide +kernel

theorem reversed_noncommuting_changes_fold :
    swapLast.order.foldl (fun s i ↦ action i s) false ≠
      (List.finRange raw.length).foldl (fun s i ↦ action i s) false := by decide +kernel

theorem identical_operations_keep_distinct_ids :
    raw.get 0 = raw.get 1 ∧ swapFirst.position 0 ≠ swapFirst.position 1 := by decide +kernel

end Controls

#verify_clean fold_eq_of_pairwise_reversals
#verify_clean fold_eq_of_inversion_commute
#verify_clean Controls.inverted_pair_commutes
#verify_clean Controls.preserved_pair_does_not_commute
#verify_clean Controls.permitted_reordering_preserves_fold
#verify_clean Controls.reversed_noncommuting_premise_fails
#verify_clean Controls.reversed_noncommuting_changes_fold
#verify_clean Controls.identical_operations_keep_distinct_ids

end FormalRV.QParamSpecSys.IndexedCommutation
