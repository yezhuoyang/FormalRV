import FormalRV.Compile.System.Protocol.SystemCheckAddressing
import FormalRV.Compile.System.Protocol.SystemKeyCoordinates

/-!
Concrete mutation controls for the finite physical-address adapter. The hand-declared layout
contains two complete two-wire target ports, with data and ancilla physical namespaces. These
controls do not assert source preparation, valid code, resource legality or a complete surgery.

Normalization preserves malformed known instructions. The existing independent `Check.word`
and `SystemCheckPhase.resolveWord` readers retain their separate responsibilities for recognizing
check orientation/basis and resolving actual primitive operands.
-/

namespace FormalRV.Compile.SystemCheckAddressingControls

open SystemSurgery SystemCheckAddressing

private def mixed : SystemKeyLayout.Layout :=
  ⟨[(.data, 5), (.data, 6), (.anc, 0), (.anc, 1)], (.anc, 21), [(.anc, 22), (.anc, 23)]⟩

private def checked : CheckedLayout := ⟨mixed, by decide +kernel⟩

private def canonical : Layout := SystemKeyCoordinates.canonical mixed

private def primary : Check :=
  ⟨true, .x, (.anc, 22),
    [.controlled 1 (.anc, 22) (.data, 5), .phase (.anc, 22),
      .controlled 2 (.anc, 22) (.anc, 0)], (.syndrome, 40)⟩

private def expected : Check :=
  { primary with atoms :=
    [.controlled 1 (.anc, 22) (.data, 0), .phase (.anc, 22),
      .controlled 2 (.anc, 22) (.data, 2)] }

private def word (check : Check) :=
  (normalizeCheck checked check).bind fun normalized ↦
    normalized.word mixed.targets.length canonical true

private def primitive (check : Check) :=
  SystemCheckAddressing.resolveWord checked true check

private def observable (check : Check) :=
  (normalizeCheck checked check).bind fun normalized ↦
    normalized.observable mixed.targets.length canonical true

theorem mixed_full_target_mapping :
    normalizeCheck checked
      { primary with atoms := mixed.targets.map (.controlled 0 (.anc, 22)) } =
        some { primary with atoms :=
          [.controlled 0 (.anc, 22) (.data, 0), .controlled 0 (.anc, 22) (.data, 1),
            .controlled 0 (.anc, 22) (.data, 2), .controlled 0 (.anc, 22) (.data, 3)] } := by
  decide +kernel

theorem exact_phase_gate_order_and_metadata :
    normalizeCheck checked primary = some expected := by decide +kernel

theorem actual_mixed_primitive_coordinates :
    primitive primary = some
      [.controlled 5 0 .z, .phase 5, .controlled 5 2 .y] := by decide +kernel

theorem retained_phase_changes_signed_observable :
    observable primary = some ⟨.minus, [.Z, .I, .Y, .I, .I]⟩ ∧
      observable { primary with atoms :=
        [.controlled 1 (.anc, 22) (.data, 5), .controlled 2 (.anc, 22) (.anc, 0)] } =
          some ⟨.plus, [.Z, .I, .Y, .I, .I]⟩ := by decide +kernel

/-- Raw data index 2 resembles a compacted ancilla target but is not a declared physical target. -/
theorem unknown_data_numeric_alias_refused :
    targetIndex 4 canonical true (.data, 2) = some 2 ∧
      normalizeCheck checked
        { primary with atoms := [.controlled 0 (.anc, 22) (.data, 2)] } = none := by
  decide +kernel

theorem unknown_ancilla_refused :
    normalizeCheck checked
      { primary with atoms := [.controlled 0 (.anc, 22) (.anc, 2)] } = none := by decide +kernel

theorem both_control_and_phase_are_resolved :
    normalizeCheck checked
      { primary with atoms := [.controlled 0 (.data, 2) (.anc, 22)] } = none ∧
      normalizeCheck checked { primary with atoms := [.phase (.anc, 2)] } = none := by
  decide +kernel

theorem unlisted_check_ancilla_refused :
    normalizeCheck checked { primary with ancilla := (.anc, 24) } = none := by decide +kernel

/-- An unused declared target remains visible when a new atom is added on it. -/
theorem extra_gate_on_idle_target_is_retained :
    normalizeCheck checked
      { primary with atoms := primary.atoms ++ [.controlled 0 (.anc, 22) (.anc, 1)] } =
        some { expected with atoms :=
          expected.atoms ++ [.controlled 0 (.anc, 22) (.data, 3)] } ∧
      observable { primary with atoms :=
        primary.atoms ++ [.controlled 0 (.anc, 22) (.anc, 1)] } ≠ observable primary := by
  decide +kernel

private def foreignCheck : Check :=
  { primary with atoms := [.controlled 0 (.anc, 22) (.anc, 23)] }

theorem foreign_check_target_retained_then_refused :
    normalizeCheck checked foreignCheck = some foreignCheck ∧
      word foreignCheck = none ∧ primitive foreignCheck = none := by decide +kernel

private def aliased : Check :=
  { primary with atoms := [.controlled 0 (.anc, 22) (.anc, 22)] }

theorem same_physical_operand_retained_then_refused :
    normalizeCheck checked aliased = some aliased ∧
      word aliased = none ∧ primitive aliased = none := by decide +kernel

private def targetPhase : Check := { primary with atoms := [.phase (.anc, 0)] }

/-- Operand resolution alone does not recognize the check's phase convention. -/
theorem target_phase_preserved_but_word_refuses :
    normalizeCheck checked targetPhase =
      some { targetPhase with atoms := [.phase (.data, 2)] } ∧
      primitive targetPhase = some [.phase 2] ∧ word targetPhase = none := by decide +kernel

private def foreignPhase : Check := { primary with atoms := [.phase (.anc, 23)] }

theorem foreign_check_phase_retained_then_refused :
    normalizeCheck checked foreignPhase = some foreignPhase ∧
      primitive foreignPhase = none ∧ word foreignPhase = none := by decide +kernel

/-- Basis is retained, and recognition remains with the existing independent word reader. -/
theorem wrong_basis_preserved_but_word_refuses :
    normalizeCheck checked { primary with basis := .z } = some { expected with basis := .z } ∧
      (primitive { primary with basis := .z }).isSome = true ∧
      word { primary with basis := .z } = none := by decide +kernel

private def reversedControl : Check :=
  { primary with atoms := [.controlled 0 (.data, 5) (.anc, 22)] }

theorem wrong_orientation_keeps_actual_operands :
    primitive reversedControl = some [.controlled 0 5 .x] ∧ word reversedControl = none := by
  decide +kernel

/-- The same direction is legitimate for a Z-basis parity check. -/
theorem z_basis_target_ancilla_is_supported :
    primitive { reversedControl with basis := .z } = some [.controlled 0 5 .x] ∧
      (word { reversedControl with basis := .z }).isSome = true := by decide +kernel

private def malformedGate : Check :=
  { primary with atoms := [.controlled 9 (.anc, 22) (.anc, 0)] }

theorem malformed_gate_retained_then_refused :
    normalizeCheck checked malformedGate = some
      { malformedGate with atoms := [.controlled 9 (.anc, 22) (.data, 2)] } ∧
      primitive malformedGate = none ∧ word malformedGate = none := by decide +kernel

private def ordered : Check :=
  { primary with atoms :=
    [.controlled 0 (.anc, 22) (.anc, 0), .controlled 1 (.anc, 22) (.anc, 0)] }

/-- Same-wire order is observable: the adapter cannot reorder this X/Z pair. -/
theorem atom_reversal_changes_observable :
    primitive ordered = some [.controlled 5 2 .x, .controlled 5 2 .z] ∧
      primitive { ordered with atoms := ordered.atoms.reverse } =
        some [.controlled 5 2 .z, .controlled 5 2 .x] ∧
      observable ordered ≠ observable { ordered with atoms := ordered.atoms.reverse } := by
  decide +kernel

private def second : Check :=
  ⟨false, .x, (.anc, 23), [.controlled 0 (.anc, 23) (.anc, 21)], (.c, 12)⟩

private def view : View :=
  ⟨(.anc, 21), [(.anc, 22), (.anc, 23)], [primary, second], [primary],
    3, [(.syndrome, 40), (.syndrome, 41)], 2, [(.c, 11), (.c, 12)], (.c, 13)⟩

private def expectedView : View :=
  { view with mergeChecks := [expected, second], parentChecks := [expected] }

theorem view_preserves_every_record_and_check_position :
    normalizeView checked view = some expectedView := by decide +kernel

theorem view_reversal_is_preserved :
    normalizeView checked { view with mergeChecks := view.mergeChecks.reverse } =
      some { expectedView with mergeChecks := [second, expected] } := by decide +kernel

/-- Record mutation remains visible; the source comparison must reject an incorrect record. -/
theorem result_record_mutation_is_not_erased :
    normalizeView checked
      { view with parentChecks := [{ primary with result := (.syndrome, 99) }] } =
      some { expectedView with parentChecks := [{ expected with result := (.syndrome, 99) }] } ∧
    normalizeView checked { view with outcomeDecodeRecords := [(.c, 99)] } =
      some { expectedView with outcomeDecodeRecords := [(.c, 99)] } := by decide +kernel

theorem wrong_carrier_or_allocated_role_refused :
    normalizeView checked { view with surgery := (.anc, 24) } = none ∧
      normalizeView checked { view with allocatedChecks := [(.anc, 22), (.anc, 24)] } = none := by
  decide +kernel

#verify_clean mixed_full_target_mapping
#verify_clean exact_phase_gate_order_and_metadata
#verify_clean actual_mixed_primitive_coordinates
#verify_clean retained_phase_changes_signed_observable
#verify_clean unknown_data_numeric_alias_refused
#verify_clean unknown_ancilla_refused
#verify_clean both_control_and_phase_are_resolved
#verify_clean unlisted_check_ancilla_refused
#verify_clean extra_gate_on_idle_target_is_retained
#verify_clean foreign_check_target_retained_then_refused
#verify_clean same_physical_operand_retained_then_refused
#verify_clean target_phase_preserved_but_word_refuses
#verify_clean foreign_check_phase_retained_then_refused
#verify_clean wrong_basis_preserved_but_word_refuses
#verify_clean wrong_orientation_keeps_actual_operands
#verify_clean z_basis_target_ancilla_is_supported
#verify_clean malformed_gate_retained_then_refused
#verify_clean atom_reversal_changes_observable
#verify_clean view_preserves_every_record_and_check_position
#verify_clean view_reversal_is_preserved
#verify_clean result_record_mutation_is_not_erased
#verify_clean wrong_carrier_or_allocated_role_refused

end FormalRV.Compile.SystemCheckAddressingControls
