import FormalRV.Compile.System.Physical.SystemArenaPrimitive
import FormalRV.Compile.System.Physical.SystemPrimitiveIndependence

/-!
Actual disjoint primitive keys resolve to disjoint operands in one common address arena.

The existing resolver supplies the complete ordered key-to-coordinate relation. Its injectivity
transports key disjointness to the existing primitive matrix commutation theorem. This result
concerns only the controlled and phase atoms of that dictionary. It does not interpret reset,
measurement, records, routes, leases, or arbitrary system operations, and does not infer any
resource capacity from the static dimension of the address arena.
-/

namespace FormalRV.Compile.SystemArenaIndependence

open SystemSurgery SystemCheckPhase SystemPrimitiveIndependence

/-- Include every actual operand; the control is never omitted from the footprint. -/
def operandKeys : Atom → List Key
  | .controlled _ control target => [control, target]
  | .phase control => [control]

/-- A successful ambient read relates every operand in its exact original position. -/
theorem resolved_operands (layout : SystemKeyLayout.Layout) (raw : Atom) (actual : Resolved)
    (accepted : SystemArenaPrimitive.resolveAtom layout raw = some actual) :
    List.Forall₂ (fun key coordinate ↦ SystemPhysicalArena.resolve layout key = some coordinate)
      (operandKeys raw) (operands actual) := by
  cases raw with
  | controlled gate control target =>
      obtain ⟨kind, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨c, hc, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨t, ht, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      split at accepted
      next =>
        cases Option.some.inj accepted
        exact List.Forall₂.cons hc (List.Forall₂.cons ht List.Forall₂.nil)
      next => contradiction
  | phase control =>
      obtain ⟨c, hc, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj accepted
      exact List.Forall₂.cons hc List.Forall₂.nil

theorem resolved_operand_origin (layout : SystemKeyLayout.Layout) (raw : Atom)
    (actual : Resolved) (accepted : SystemArenaPrimitive.resolveAtom layout raw = some actual)
    (coordinate : Nat) (member : coordinate ∈ operands actual) :
    ∃ key ∈ operandKeys raw, SystemPhysicalArena.resolve layout key = some coordinate := by
  have lineage := resolved_operands layout raw actual accepted
  obtain ⟨index, rfl⟩ := List.mem_iff_get.mp member
  have bound : index.val < (operandKeys raw).length := by
    simpa only [lineage.length_eq] using index.isLt
  exact ⟨(operandKeys raw).get ⟨index.val, bound⟩, List.get_mem _ _,
    lineage.get bound index.isLt⟩

theorem resolved_valid (layout : SystemKeyLayout.Layout) (raw : Atom) (actual : Resolved)
    (accepted : SystemArenaPrimitive.resolveAtom layout raw = some actual) :
    Valid (SystemPhysicalArena.keys layout).length actual := by
  have bounds := SystemArenaPrimitive.resolved_bounds layout raw actual accepted
  cases actual <;> exact bounds

/-- Equal returned coordinates cannot hide two different physical keys. -/
theorem resolved_disjoint (layout : SystemKeyLayout.Layout) (left right : Atom)
    (actualLeft actualRight : Resolved)
    (leftAccepted : SystemArenaPrimitive.resolveAtom layout left = some actualLeft)
    (rightAccepted : SystemArenaPrimitive.resolveAtom layout right = some actualRight)
    (disjoint : List.Disjoint (operandKeys left) (operandKeys right)) :
    List.Disjoint (operands actualLeft) (operands actualRight) := by
  intro coordinate inLeft inRight
  obtain ⟨leftKey, leftMember, leftResolved⟩ :=
    resolved_operand_origin layout left actualLeft leftAccepted coordinate inLeft
  obtain ⟨rightKey, rightMember, rightResolved⟩ :=
    resolved_operand_origin layout right actualRight rightAccepted coordinate inRight
  have same := SystemPhysicalArena.resolve_injective layout leftResolved rightResolved
  subst rightKey
  exact disjoint leftMember rightMember

/-- Physical operand disjointness suffices for these successfully resolved primitive matrices. -/
theorem matrix_commute (layout : SystemKeyLayout.Layout) (left right : Atom)
    (actualLeft actualRight : Resolved)
    (leftAccepted : SystemArenaPrimitive.resolveAtom layout left = some actualLeft)
    (rightAccepted : SystemArenaPrimitive.resolveAtom layout right = some actualRight)
    (disjoint : List.Disjoint (operandKeys left) (operandKeys right)) :
    Commute (actualLeft.matrix (SystemPhysicalArena.keys layout).length)
      (actualRight.matrix (SystemPhysicalArena.keys layout).length) :=
  SystemPrimitiveIndependence.matrix_commute (SystemPhysicalArena.keys layout).length
    actualLeft actualRight (resolved_valid layout left actualLeft leftAccepted)
    (resolved_valid layout right actualRight rightAccepted)
    (resolved_disjoint layout left right actualLeft actualRight leftAccepted rightAccepted disjoint)

namespace Controls

private def layout : SystemKeyLayout.Layout where
  targets := [(.data, 2), (.data, 4)]
  carrier := (.anc, 8)
  checks := [(.anc, 9), (.anc, 10)]

theorem resolves_full_controlled_operands :
    SystemArenaPrimitive.resolveAtom layout (.controlled 2 (.anc, 9) (.data, 2)) =
      some (.controlled 3 0 .y) := by decide +kernel

theorem actual_disjoint_primitives_commute :
    Commute ((Resolved.controlled 3 0 .y).matrix (SystemPhysicalArena.keys layout).length)
      ((Resolved.controlled 4 1 .x).matrix (SystemPhysicalArena.keys layout).length) :=
  matrix_commute layout (.controlled 2 (.anc, 9) (.data, 2))
    (.controlled 0 (.anc, 10) (.data, 4)) (.controlled 3 0 .y) (.controlled 4 1 .x)
    (by decide +kernel) (by decide +kernel) (by simp [operandKeys])

/-- A small unknown data index is not treated as an already normalized coordinate. -/
theorem unknown_data_key_refused :
    SystemArenaPrimitive.resolveAtom layout (.controlled 0 (.anc, 9) (.data, 0)) = none := by
  decide +kernel

theorem unknown_phase_key_refused :
    SystemArenaPrimitive.resolveAtom layout (.phase (.anc, 0)) = none := by decide +kernel

theorem aliased_control_target_refused :
    SystemArenaPrimitive.resolveAtom layout (.controlled 0 (.data, 2) (.data, 2)) = none := by
  decide +kernel

theorem unknown_controlled_gate_refused :
    SystemArenaPrimitive.resolveAtom layout (.controlled 3 (.anc, 9) (.data, 2)) = none := by
  decide +kernel

end Controls

#verify_clean resolved_operands
#verify_clean resolved_operand_origin
#verify_clean resolved_valid
#verify_clean resolved_disjoint
#verify_clean matrix_commute
#verify_clean Controls.resolves_full_controlled_operands
#verify_clean Controls.actual_disjoint_primitives_commute
#verify_clean Controls.unknown_data_key_refused
#verify_clean Controls.unknown_phase_key_refused
#verify_clean Controls.aliased_control_target_refused
#verify_clean Controls.unknown_controlled_gate_refused

end FormalRV.Compile.SystemArenaIndependence
