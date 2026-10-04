import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths

/-! Dynamic loop occurrences carry separate local choices. The decomposition is relational:
it does not enumerate Boolean assignments and does not require two occurrences of the same
gadget or source instruction to return the same branch. Local trace reification composes using
the existing canonical substitution relation. -/
namespace FormalRV.QParamSpecSys.SystemPathChoices
open SystemInstrumentPaths SystemInstrumentTrace FormalRV.System.SysProg
set_option autoImplicit false

theorem trips_iff (allowed : Nat → Language) (indices : List Nat) (events : List Event) :
    trips allowed indices events ↔
      ∃ selected : List (List Event), List.Forall₂ allowed indices selected ∧
        selected.flatten = events := by
  induction indices generalizing events with
  | nil =>
      constructor
      · intro emptyTrace
        exact ⟨[], .nil, emptyTrace.symm⟩
      · rintro ⟨selected, related, rfl⟩
        cases related
        rfl
  | cons i indices ih =>
      constructor
      · rintro ⟨head, tail, permitted, rest, rfl⟩
        obtain ⟨selected, related, rfl⟩ := (ih tail).mp rest
        exact ⟨head :: selected, .cons permitted related, rfl⟩
      · rintro ⟨selected, related, rfl⟩
        cases related with
        | cons permitted related =>
            exact ⟨_, _, permitted, (ih _).mpr ⟨_, related, rfl⟩, rfl⟩

/-- A symbolic local choice at each loop index yields a whole-loop source path for any length. -/
theorem trips_selected (allowed : Nat → Language) (indices : List Nat)
    (selected : Nat → List Event) (localProof : ∀ i ∈ indices, allowed i (selected i)) :
    trips allowed indices (indices.flatMap selected) := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
      exact ⟨selected i, indices.flatMap selected, localProof i (by simp),
        ih (fun j member ↦ localProof j (by simp [member])), rfl⟩

/-- Reify each scoped occurrence locally, then concatenate; no field-level checker is repeated. -/
theorem reifies_flatten {events : List (List Event)} {ops : List (List SysOp)}
    (localProof : List.Forall₂ Reifies events ops) : Reifies events.flatten ops.flatten := by
  induction localProof with
  | nil => exact .nil
  | cons head _ ih => exact reifies_append head ih

/-- Reusing an index is not permission to reuse that occurrence's runtime choice. -/
theorem repeated_occurrences_can_differ (i : Nat) (event : Event) :
    trips (fun _ events ↦ events = [] ∨ events = [event]) [i, i] [event] := by
  exact ⟨[], [event], Or.inl rfl,
    ⟨[event], [], Or.inr rfl, rfl, rfl⟩, rfl⟩

#verify_clean trips_iff
#verify_clean trips_selected
#verify_clean reifies_flatten
#verify_clean repeated_occurrences_can_differ
end FormalRV.QParamSpecSys.SystemPathChoices
