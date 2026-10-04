import FormalRV.Compile.System.Protocol.SystemCheckPhase

/-!
Disjoint addressed primitives commute in the existing phase-aware matrix interpretation.

The footprint contains every operand, including the control. Validity bounds those coordinates
and separates a controlled primitive's own operands. The normalized projector and phase-axis
identities preserve their exact complex scalars. No operation resolver, physical placement,
resource rule, or quantum interpreter is added here.
-/

namespace FormalRV.Compile.SystemPrimitiveIndependence

open FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.Compile.SystemCheckPhase FormalRV.Compile.SystemPhasePrimitive

/-- All actual coordinates used by the existing resolved primitive. -/
def operands : Resolved → List Nat
  | .controlled control target _ => [control, target]
  | .phase control => [control]

/-- Coordinates are inside the common matrix width; controlled operands are distinct. -/
def Valid (width : Nat) : Resolved → Prop
  | .controlled control target _ => control ≠ target ∧ control < width ∧ target < width
  | .phase control => control < width

instance (width : Nat) (primitive : Resolved) : Decidable (Valid width primitive) := by
  cases primitive <;> unfold Valid <;> infer_instance

theorem valid_iff_operands (width : Nat) (primitive : Resolved) :
    Valid width primitive ↔
      (operands primitive).Nodup ∧ ∀ q ∈ operands primitive, q < width := by
  cases primitive <;> simp [Valid, operands]

private theorem single_axis_commute (width left right : Nat) (leftKind rightKind : PKind)
    (leftBound : left < width) (different : left ≠ right) :
    Commute (axisMat width [⟨left, leftKind⟩]) (axisMat width [⟨right, rightKind⟩]) := by
  exact axisMat_comm_of_commF width (by simp [sortedStrict])
    (by simp [PauliProduct.width]; omega)
    (commF_singles_disjoint left right leftKind rightKind (Ne.symm different))

private theorem matrix_commutes_axis (width : Nat) (primitive : Resolved)
    (valid : Valid width primitive) (q : Nat) (kind : PKind)
    (outside : q ∉ operands primitive) :
    Commute (primitive.matrix width) (axisMat width [⟨q, kind⟩]) := by
  cases primitive with
  | phase control =>
      simp only [operands, List.mem_singleton] at outside
      change Commute (phaseMatrix width control) _
      rw [phaseMatrix_eq_axis]
      exact single_axis_commute width control q .z kind valid (Ne.symm outside)
  | controlled control target targetKind =>
      obtain ⟨different, controlBound, targetBound⟩ := valid
      have controlOutside : control ≠ q := by
        intro equal
        exact outside (by simp [operands, ← equal])
      have targetOutside : target ≠ q := by
        intro equal
        exact outside (by simp [operands, ← equal])
      have controlCommutes :=
        single_axis_commute width control q .z kind controlBound controlOutside
      have targetCommutes :=
        single_axis_commute width target q targetKind kind targetBound targetOutside
      change Commute (controlledMatrix width control target targetKind) _
      rw [controlledMatrix_projector width control target targetKind different controlBound]
      exact (((Commute.one_left _).add_left controlCommutes).add_left targetCommutes).sub_left
        (controlCommutes.mul_left targetCommutes) |>.smul_left ((2 : ℂ)⁻¹)

/-- Disjoint full operand lists imply exact matrix commutation for valid primitives. -/
theorem matrix_commute (width : Nat) (left right : Resolved)
    (leftValid : Valid width left) (rightValid : Valid width right)
    (disjoint : List.Disjoint (operands left) (operands right)) :
    Commute (left.matrix width) (right.matrix width) := by
  have outside : ∀ q ∈ operands right, q ∉ operands left := by
    intro q inRight inLeft
    exact disjoint inLeft inRight
  cases right with
  | phase control =>
      change Commute _ (phaseMatrix width control)
      rw [phaseMatrix_eq_axis]
      exact matrix_commutes_axis width left leftValid control .z
        (outside control (by simp [operands]))
  | controlled control target targetKind =>
      obtain ⟨different, controlBound, _targetBound⟩ := rightValid
      have controlCommutes := matrix_commutes_axis width left leftValid control .z
        (outside control (by simp [operands]))
      have targetCommutes := matrix_commutes_axis width left leftValid target targetKind
        (outside target (by simp [operands]))
      change Commute _ (controlledMatrix width control target targetKind)
      rw [controlledMatrix_projector width control target targetKind different controlBound]
      exact (((Commute.one_right _).add_right controlCommutes).add_right targetCommutes).sub_right
        (controlCommutes.mul_right targetCommutes) |>.smul_right ((2 : ℂ)⁻¹)

theorem matrix_mul_comm (width : Nat) (left right : Resolved)
    (leftValid : Valid width left) (rightValid : Valid width right)
    (disjoint : List.Disjoint (operands left) (operands right)) :
    left.matrix width * right.matrix width = right.matrix width * left.matrix width :=
  (matrix_commute width left right leftValid rightValid disjoint).eq

namespace Controls

theorem disjoint_phases :
    Commute ((Resolved.phase 0).matrix 2) ((Resolved.phase 1).matrix 2) :=
  matrix_commute 2 (.phase 0) (.phase 1) (by decide +kernel) (by decide +kernel)
    (by simp [operands])

theorem disjoint_controlled_phase (kind : PKind) :
    Commute ((Resolved.controlled 0 1 kind).matrix 3) ((Resolved.phase 2).matrix 3) :=
  matrix_commute 3 (.controlled 0 1 kind) (.phase 2) (by simp [Valid]) (by decide +kernel)
    (by simp [operands])

theorem disjoint_phase_controlled (kind : PKind) :
    Commute ((Resolved.phase 2).matrix 3) ((Resolved.controlled 0 1 kind).matrix 3) :=
  matrix_commute 3 (.phase 2) (.controlled 0 1 kind) (by decide +kernel) (by simp [Valid])
    (by simp [operands])

/-- This includes controlled Y with its exact complex phase normalization. -/
theorem disjoint_controlled_primitives (leftKind rightKind : PKind) :
    Commute ((Resolved.controlled 0 1 leftKind).matrix 4)
      ((Resolved.controlled 2 3 rightKind).matrix 4) :=
  matrix_commute 4 (.controlled 0 1 leftKind) (.controlled 2 3 rightKind)
    (by simp [Valid]) (by simp [Valid]) (by simp [operands])

theorem shared_control_is_not_disjoint :
    ¬ List.Disjoint (operands (.controlled 0 1 .x))
      (operands (.controlled 0 2 .z)) := by simp [operands]

theorem phase_on_target_is_not_disjoint :
    ¬ List.Disjoint (operands (.controlled 0 1 .x)) (operands (.phase 1)) := by simp [operands]

theorem coincident_control_target_invalid :
    ¬ Valid 2 (.controlled 1 1 .y) := by decide +kernel

theorem out_of_width_target_invalid :
    ¬ Valid 2 (.controlled 0 2 .z) := by decide +kernel

end Controls

#verify_clean valid_iff_operands
#verify_clean matrix_commute
#verify_clean matrix_mul_comm
#verify_clean Controls.disjoint_phases
#verify_clean Controls.disjoint_controlled_phase
#verify_clean Controls.disjoint_phase_controlled
#verify_clean Controls.disjoint_controlled_primitives
#verify_clean Controls.shared_control_is_not_disjoint
#verify_clean Controls.phase_on_target_is_not_disjoint
#verify_clean Controls.coincident_control_target_invalid
#verify_clean Controls.out_of_width_target_invalid

end FormalRV.Compile.SystemPrimitiveIndependence
