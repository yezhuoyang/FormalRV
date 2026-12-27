import FormalRV.QParamSpecSys.Materialize.ParameterScope

/-!
# Allocation-release search

This module defines the allocation-release search `search`, independent of the alias predicate. A
conservative alias predicate may report extra uses, but must not omit a real use. Searching from the end
keeps the same release position as a full `forward` scan (`search_eq_forward`, `search_spec`,
`actual_use_before`). This proves source-position safety; translating that position into time still
requires the schedule's ordering proof.
-/
namespace FormalRV.QParamSpecSys.LastUse
set_option autoImplicit false

/-- Search `count` positions strictly after the allocation at `first`. -/
def search (first : Nat) (uses : Nat → Bool) : Nat → Nat
  | 0 => first
  | count + 1 =>
      if uses (first + count + 1) then first + count + 1 else search first uses count

/-- Reference forward scan, retaining the most recent possible use. -/
def forward (first : Nat) (uses : Nat → Bool) : Nat → Nat
  | 0 => first
  | count + 1 =>
      let earlier := forward first uses count
      if uses (first + count + 1) then first + count + 1 else earlier

theorem search_eq_forward (first count : Nat) (uses : Nat → Bool) :
    search first uses count = forward first uses count := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [search, forward, ih]

/-- The answer stays in scope, is an allocation or a possible use, and has no later use. -/
theorem search_spec (first count : Nat) (uses : Nat → Bool) :
    first ≤ search first uses count ∧
    search first uses count ≤ first + count ∧
    (search first uses count = first ∨ uses (search first uses count) = true) ∧
    ∀ j, search first uses count < j → j ≤ first + count → uses j = false := by
  induction count with
  | zero =>
      exact ⟨le_rfl, le_rfl, Or.inl rfl, fun j hj hb ↦ by
        simp only [search] at hj
        omega⟩
  | succ count ih =>
      simp only [search]
      split <;> rename_i h
      · refine ⟨by omega, by omega, Or.inr h, ?_⟩
        intro j hj hb
        omega
      · refine ⟨ih.1, by omega, ih.2.2.1, ?_⟩
        intro j hj hb
        by_cases he : j = first + count + 1
        · subst j
          simpa using! h
        · exact ih.2.2.2 j hj (by omega)

/-- Every actual use is at or before the result when the alias test is conservative. -/
theorem actual_use_before (first count : Nat) (uses : Nat → Bool) (actual : Nat → Prop)
    (conservative : ∀ j, first < j → j ≤ first + count → actual j → uses j = true)
    (j : Nat) (hj : first ≤ j) (hb : j ≤ first + count) (ha : actual j) :
    j ≤ search first uses count := by
  by_contra h
  have spec := search_spec first count uses
  have yes := conservative j (by omega) hb ha
  have no := spec.2.2.2 j (by omega) hb
  simp_all

#verify_clean search_eq_forward
#verify_clean search_spec
#verify_clean actual_use_before
end FormalRV.QParamSpecSys.LastUse
