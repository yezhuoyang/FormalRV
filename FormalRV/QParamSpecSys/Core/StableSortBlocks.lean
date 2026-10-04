import FormalRV.QParamSpecSys.Core.StableSort

/-! Stable sorting distributes over already ordered blocks. Internal events may interleave;
equal keys retain their original block order. No antisymmetry assumption equates tied events.
-/
namespace FormalRV.QParamSpecSys.StableSortBlocks
set_option autoImplicit false

theorem insert_append {α : Type} (relation : α → α → Prop) [DecidableRel relation]
    (item : α) (left right : List α) (before : ∀ other ∈ right, relation item other) :
    List.orderedInsert relation item (left ++ right) =
      List.orderedInsert relation item left ++ right := by
  induction left with
  | nil =>
    cases right with
    | nil => rfl
    | cons other rest =>
      simp only [List.nil_append, List.orderedInsert_nil, List.singleton_append]
      exact List.orderedInsert_cons_of_le relation rest (before other List.mem_cons_self)
  | cons head rest ih =>
    simp only [List.cons_append, List.orderedInsert_cons]
    split <;> simp_all only [List.cons_append]

theorem sort_append {α : Type} (relation : α → α → Prop) [DecidableRel relation]
    (left right : List α) (before : ∀ a ∈ left, ∀ b ∈ right, relation a b) :
    (left ++ right).insertionSort relation =
      left.insertionSort relation ++ right.insertionSort relation := by
  induction left with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.cons_append, List.insertionSort_cons]
    rw [ih (fun a member ↦ before a (List.mem_cons_of_mem head member))]
    apply insert_append
    intro b member
    exact before head List.mem_cons_self b ((List.mem_insertionSort relation).mp member)

theorem sort_flatMap {α β : Type} (relation : α → α → Prop) [DecidableRel relation]
    (indices : List β) (body : β → List α)
    (between : indices.Pairwise (fun i j ↦ ∀ a ∈ body i, ∀ b ∈ body j, relation a b)) :
    (indices.flatMap body).insertionSort relation =
      indices.flatMap (fun i ↦ (body i).insertionSort relation) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨first, ordered⟩ := List.pairwise_cons.mp between
    rw [List.flatMap_cons, sort_append, ih ordered]
    · rfl
    · intro a member b later
      obtain ⟨j, present, included⟩ := List.mem_flatMap.mp later
      exact first j present a member b included

#verify_clean insert_append
#verify_clean sort_append
#verify_clean sort_flatMap

end FormalRV.QParamSpecSys.StableSortBlocks
