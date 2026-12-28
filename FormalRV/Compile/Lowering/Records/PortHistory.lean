import FormalRV.Compile.Execution.Guarded.GuardedPreparationCursor

/-!
# Active-port histories

This module defines actual active-port histories, newest first: a `Write` binds ports (`bind`), and
`apply` folds a history over an initial `Map`. Reserved but skipped preparations contribute no
bindings, a multi-port delivery writes all its ports (`span`, `apply_span`), and a later partial
overwrite changes only the addressed slots (`apply_append`, `absent`). `prepare` shows the history
has the same semantics as the published preparation cursor, and `map_ports` that renaming ports
commutes with `apply`.
-/

namespace FormalRV.Compile.PortHistory

open FormalRV.QParamPPM
open GuardedPreparationCursor (Cursor)

abbrev Port := String × Nat × Nat
abbrev Map := Nat → Option Port

structure Write where
  source : Nat
  port : Port

def bind (write : Write) (initial : Map) : Map :=
  fun i ↦ if i = write.source then some write.port else initial i

def apply (writes : List Write) (initial : Map) : Map := writes.foldr bind initial

theorem apply_append (newer older : List Write) (initial : Map) :
    apply (newer ++ older) initial = apply newer (apply older initial) := by
  simp [apply, List.foldr_append]

theorem absent (writes : List Write) (initial : Map) (i : Nat)
    (disjoint : ∀ w ∈ writes, i ≠ w.source) : apply writes initial i = initial i := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
      change (if i = w.source then _ else apply rest initial i) = _
      rw [ite_eq_right (disjoint w (by simp))]
      exact ih (fun w hw ↦ disjoint w (by simp [hw]))

def span (family : String) (source patch : Nat) : Nat → List Write
  | 0 => []
  | count + 1 => ⟨source, family, patch, 0⟩ :: span family (source + 1) (patch + 1) count

theorem apply_span (family : String) (source patch count : Nat) (initial : Map) (i : Nat) :
    apply (span family source patch count) initial i =
      if source ≤ i ∧ i < source + count then some (family, patch + (i - source), 0)
      else initial i := by
  induction count generalizing source patch with
  | zero => simp [span, apply]
  | succ count ih =>
      change (if i = source then some (family, patch, 0)
        else apply (span family (source + 1) (patch + 1) count) initial i) = _
      rw [ih]
      by_cases equal : i = source
      · subst i
        simp
      · by_cases inside : source ≤ i ∧ i < source + (count + 1)
        · have next : source + 1 ≤ i ∧ i < source + 1 + count := by omega
          have shift : patch + 1 + (i - (source + 1)) = patch + (i - source) := by omega
          simp only [ite_eq_right equal, ite_eq_left inside, ite_eq_left next, shift]
        · have next : ¬(source + 1 ≤ i ∧ i < source + 1 + count) := by omega
          rw [ite_eq_right equal, ite_eq_right next, ite_eq_right inside]

theorem prepare (cursor : Cursor) (taken : Bool) (species : MagicSpecies) (source : Nat) :
    (cursor.prepare taken species source).addressing.ancilla =
      apply (if taken then span cursor.family source cursor.reserved
        (PreparationExecution.arity species) else []) cursor.addressing.ancilla := by
  funext i
  cases taken with
  | false => rfl
  | true =>
      simp only [ite_true]
      rw [apply_span]
      rfl

theorem map_ports (f : Port → Port) (writes : List Write) (initial : Map) (i : Nat) :
    apply (writes.map (fun w ↦ { w with port := f w.port }))
      (fun j ↦ (initial j).map f) i = (apply writes initial i).map f := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
      change (if i = w.source then some (f w.port) else _) =
        (if i = w.source then some w.port else _).map f
      by_cases same : i = w.source
      · simp only [ite_eq_left same, Option.map_some]
      · simp only [ite_eq_right same]
        exact ih

#verify_clean apply_append
#verify_clean absent
#verify_clean apply_span
#verify_clean prepare
#verify_clean map_ports

end FormalRV.Compile.PortHistory
