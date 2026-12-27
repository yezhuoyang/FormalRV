import Mathlib.Data.List.Sort
import FormalRV.Verifier.ProofGate

/-!
# Stable sorting for certificate ordering

This module replaces quadratic certificate ordering without changing tie order. Timestamp comparison is
only a total preorder, so different operations can have equal keys and antisymmetric-sort uniqueness
does not apply; the proof uses the stable insertion position of Lean's merge sort
(`merge_eq_insertion`). `sort`, `fastSort`, `byTime` and `byTimeRank` are the sorts, with `sort_eq`,
`byTime_eq` and `byTimeRank_eq`, and `tied_events` checks a tie.
-/
namespace FormalRV.QParamSpecSys.StableSort
set_option autoImplicit false

private theorem insert_at {α : Type} (r : α → α → Prop) [DecidableRel r] (a : α)
    (left right : List α) (before : ∀ b ∈ left, ¬ r a b) (after : ∀ b ∈ right, r a b) :
    List.orderedInsert r a (left ++ right) = left ++ a :: right := by
  induction left with
  | nil => cases right with
    | nil => rfl
    | cons b rest => simp [after b (by simp)]
  | cons b rest ih =>
    simp only [List.cons_append, List.orderedInsert, ite_eq_right (before b (by simp))]
    rw [ih (fun c h ↦ before c (by simp [h]))]

/-- Stable merge sort equals stable insertion sort even when different items have equal keys. -/
theorem merge_eq_insertion {α : Type} (r : α → α → Prop) [DecidableRel r]
    (transitive : ∀ a b c, r a b → r b c → r a c)
    (total : ∀ a b, r a b ∨ r b a) (items : List α) :
    items.mergeSort (fun a b ↦ decide (r a b)) = items.insertionSort r := by
  have transB : ∀ a b c, decide (r a b) = true → decide (r b c) = true →
      decide (r a c) = true := by simpa using! transitive
  have totalB : ∀ a b, (decide (r a b) || decide (r b a)) = true := by simpa using! total
  induction items with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨left, right, output, prior, before⟩ := List.mergeSort_cons transB totalB a rest
    have sorted := List.pairwise_mergeSort transB totalB (a :: rest)
    rw [output] at sorted
    have after : ∀ b ∈ right, r a b := by
      simpa using! (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    rw [List.insertionSort_cons, ← ih, prior, output]
    exact (insert_at r a left right (by simpa using! before) after).symm

/-- Fuel is an executable structural argument; insufficient fuel is excluded by the theorem.
The core library sort is not definitionally reducible through its public module interface. -/
def mergeFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, left, right => left ++ right
  | _ + 1, [], right => right
  | _ + 1, left, [] => left
  | fuel + 1, a :: left, b :: right =>
      if le a b then a :: mergeFuel le fuel left (b :: right)
      else b :: mergeFuel le fuel (a :: left) right

theorem mergeFuel_eq {α : Type} (le : α → α → Bool) (fuel : Nat) (left right : List α)
    (enough : left.length + right.length ≤ fuel) :
    mergeFuel le fuel left right = List.merge left right le := by
  induction fuel generalizing left right with
  | zero => have : left = [] ∧ right = [] := by simpa using! enough
            rcases this with ⟨rfl, rfl⟩; simp [mergeFuel]
  | succ fuel ih =>
    cases left with
    | nil => simp [mergeFuel]
    | cons a left =>
      cases right with
      | nil => simp [mergeFuel]
      | cons b right =>
        simp only [mergeFuel, List.merge]
        split <;> congr 1 <;> apply ih <;> simp_all <;> omega

def sortFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0, items => items
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | fuel + 1, a :: b :: rest =>
      let items := a :: b :: rest
      let middle := (items.length + 1) / 2
      let left := sortFuel le fuel (items.take middle)
      let right := sortFuel le fuel (items.drop middle)
      mergeFuel le (left.length + right.length) left right

theorem sortFuel_eq {α : Type} (le : α → α → Bool) (fuel : Nat) (items : List α)
    (enough : items.length ≤ fuel) : sortFuel le fuel items = items.mergeSort le := by
  induction fuel generalizing items with
  | zero => have : items = [] := by simpa using! enough
            subst items; simp [sortFuel]
  | succ fuel ih =>
    cases items with
    | nil => simp [sortFuel]
    | cons a tail =>
      cases tail with
      | nil => simp [sortFuel]
      | cons b rest =>
        have leftBound : ((a :: b :: rest).take (((a :: b :: rest).length + 1) / 2)).length ≤
            fuel := by simp only [List.length_take, List.length_cons] at *; omega
        have rightBound : ((a :: b :: rest).drop (((a :: b :: rest).length + 1) / 2)).length ≤
            fuel := by simp only [List.length_drop, List.length_cons] at *; omega
        simp only [sortFuel, mergeFuel_eq le _ _ _ (Nat.le_refl _),
          ih _ leftBound, ih _ rightBound]
        rw [List.mergeSort]
        simp [List.MergeSort.Internal.splitInTwo, List.splitAt_eq]

def sort {α : Type} (le : α → α → Bool) (items : List α) := sortFuel le items.length items

theorem sort_eq {α : Type} (le : α → α → Bool) (items : List α) :
    sort le items = items.mergeSort le := sortFuel_eq le _ _ (Nat.le_refl _)

def fastSort {α : Type} (le : α → α → Bool) (items : List α) := items.mergeSort le

@[csimp] theorem sort_runtime : @sort = @fastSort := by
  funext α le items
  exact sort_eq le items

def byTime {α : Type} (time : α → Nat) (items : List α) : List α :=
  sort (fun a b ↦ decide (time a ≤ time b)) items

theorem byTime_eq {α : Type} (time : α → Nat) (items : List α) :
    byTime time items = items.insertionSort (fun a b ↦ time a ≤ time b) :=
  (sort_eq _ _).trans (merge_eq_insertion (fun a b ↦ time a ≤ time b)
    (fun _ _ _ ↦ Nat.le_trans) (fun _ _ ↦ Nat.le_total _ _) items)

def byTimeRank {α : Type} (time rank : α → Nat) (items : List α) : List α :=
  sort (fun a b ↦ decide (time a < time b ∨ time a = time b ∧ rank a ≤ rank b)) items

theorem byTimeRank_eq {α : Type} (time rank : α → Nat) (items : List α) :
    byTimeRank time rank items = items.insertionSort
      (fun a b ↦ time a < time b ∨ time a = time b ∧ rank a ≤ rank b) := by
  apply (sort_eq _ _).trans
  apply merge_eq_insertion
  · intro a b c ab bc; omega
  · intro a b; omega

#verify_clean merge_eq_insertion
#verify_clean mergeFuel_eq
#verify_clean sortFuel_eq
#verify_clean sort_runtime
#verify_clean byTime_eq
#verify_clean byTimeRank_eq

theorem tied_events : byTimeRank (fun entry : Nat × Nat × Nat ↦ entry.1)
    (fun entry ↦ entry.2.1) [(4, 1, 0), (4, 0, 1), (4, 1, 2), (0, 1, 3), (4, 0, 4)] =
      [(0, 1, 3), (4, 0, 1), (4, 0, 4), (4, 1, 0), (4, 1, 2)] := by decide +kernel
#verify_clean tied_events
end FormalRV.QParamSpecSys.StableSort
