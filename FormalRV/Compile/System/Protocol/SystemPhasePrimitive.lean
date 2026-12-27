import FormalRV.Compile.System.Protocol.SystemPrimitive

/-!
# Addressed controlled-Pauli dictionary into the phase-aware rotation semantics

This module maps addressed controlled-Pauli gates into the existing phase-aware rotation semantics:
`controlledRots` and `phaseRots` give the rotations, and `controlledMatrix` and `phaseMatrix` the
normalized matrices. `controlledRots_x`, `controlledRots_bounded`, `controlledRots_denote` and
`controlledMatrix_projector` give the exact controlled gate, `controlledMatrix_x_eq_applyMat` calibrates
the X case against the independent `Gate.applyNat` matrix, and `phaseMatrix_eq_axis`,
`phaseMatrix_high` and `phaseMatrix_high_negative` cover the addressed Z.

## Phase conventions and scope

The three signed quarter rotations carry the exact global factor `exp(iπ/4)`; its inverse normalizes
the entire controlled gate. A half rotation implementing an addressed Z carries `-i`, normalized by `i`.
The Z on a check ancilla is then a relative control-sector sign, which is retained by
`controlledCheck (-1)` and must not be erased as a global phase. The same addressed tensor convention
covers X, Y and Z, with no new channel semantics. This module declares a virtual primitive refinement;
it does not expand actual system calls or assign additional machine resource charges to the
mathematical rotation dictionary.
-/

namespace FormalRV.Compile.SystemPhasePrimitive

open Matrix FormalRV.PauliRotation
open FormalRV.Framework.PauliSem
open FormalRV.PPM.Prog
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryTensor
open FormalRV.Compile.SystemPrimitive FormalRV.Compile.SystemControlled
open FormalRV.Compile.SignedPauliMatrix FormalRV.Compile.CodeInterpretation
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

/-- The actual control and target indices parameterize the existing rotation syntax. -/
def controlledRots (c t : Nat) (kind : PKind) : List Rot :=
  [⟨false, .piQuarter, mk2 c .z t kind⟩,
   ⟨true, .piQuarter, [⟨c, .z⟩]⟩,
   ⟨true, .piQuarter, [⟨t, kind⟩]⟩]

def phaseRots (c : Nat) : List Rot := [⟨false, .piHalf, [⟨c, .z⟩]⟩]

noncomputable def controlledMatrix (width c t : Nat) (kind : PKind) :
    Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ :=
  phaseC (-(Real.pi / 4)) • seqDenote width (controlledRots c t kind)

noncomputable def phaseMatrix (width c : Nat) :
    Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ :=
  Complex.I • seqDenote width (phaseRots c)

/-- The X specialization is exactly the existing CNOT rotation dictionary. -/
theorem controlledRots_x (c t : Nat) : controlledRots c t .x = gateRots (.CX c t) := rfl

/-- Every rotation axis remains canonical and inside the declared width. -/
theorem controlledRots_bounded (width c t : Nat) (kind : PKind) (hct : c ≠ t)
    (hc : c < width) (ht : t < width) :
    ∀ r ∈ controlledRots c t kind,
      sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ width := by
  intro r member
  simp only [controlledRots, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩ <;> unfold mk2 <;> by_cases h : c < t <;>
      simp [h, sortedStrict, PauliProduct.width] <;> omega
  · exact ⟨rfl, by simp [PauliProduct.width]; omega⟩
  · exact ⟨rfl, by simp [PauliProduct.width]; omega⟩

/-- The existing controlled-involution theorem supplies the full complex phase exactly. -/
theorem controlledRots_denote (width c t : Nat) (kind : PKind) (hct : c ≠ t)
    (hc : c < width) :
    seqDenote width (controlledRots c t kind) = phaseC (Real.pi / 4) •
      ((2 : ℂ)⁻¹ • (1 + axisMat width [⟨c, .z⟩] + axisMat width [⟨t, kind⟩] -
        axisMat width [⟨c, .z⟩] * axisMat width [⟨t, kind⟩])) := by
  have hcomm : axisMat width [(⟨c, .z⟩ : PFactor)] * axisMat width [⟨t, kind⟩] =
      axisMat width [⟨t, kind⟩] * axisMat width [(⟨c, .z⟩ : PFactor)] :=
    axisMat_comm_of_commF width (by simp [sortedStrict])
      (by simp [PauliProduct.width]; omega)
      (commF_singles_disjoint c t .z kind (fun h ↦ hct h.symm))
  simp only [controlledRots, seqDenote, Rot.denote, Rot.theta, RAngle.val,
    Bool.false_eq_true, ite_false, ite_true, Matrix.one_mul]
  rw [axisMat_mk2_split width c t .z kind hct]
  exact rot_controlled_pauli (axisMat_mul_self width _) (axisMat_mul_self width _) hcomm

/-- Exact normalized controlled gate, before changing tensor coordinates. -/
theorem controlledMatrix_projector (width c t : Nat) (kind : PKind) (hct : c ≠ t)
    (hc : c < width) :
    controlledMatrix width c t kind = (2 : ℂ)⁻¹ •
      (1 + axisMat width [⟨c, .z⟩] + axisMat width [⟨t, kind⟩] -
        axisMat width [⟨c, .z⟩] * axisMat width [⟨t, kind⟩]) := by
  rw [controlledMatrix, controlledRots_denote width c t kind hct hc, smul_smul,
    phaseC_add, neg_add_cancel]
  simp [phaseC]

/-- This refinement preserves the independent addressed Boolean CNOT semantics exactly. -/
theorem controlledMatrix_x_eq_applyMat (width c t : Nat) (hct : c ≠ t)
    (hc : c < width) (ht : t < width) :
    controlledMatrix width c t .x = applyMat width (.CX c t) := by
  rw [controlledMatrix_projector width c t .x hct hc, cnot_projector width c t hct hc ht]

/-- All three target Paulis share the same explicit high-check address equivalence. -/
theorem controlledMatrix_high (n q : Nat) (kind : PKind) (hq : q < n) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm
        (controlledMatrix (n + 1) n q kind) =
      controlledCheck (signedMatrix n (singlePauli n q (kindPauli kind))) := by
  rw [controlledMatrix_projector (n + 1) n q kind (by omega) (by omega)]
  change Matrix.reindexAlgEquiv ℂ ℂ (surgeryIndex n).symm _ = _
  simp only [map_smul, map_sub, map_add, map_mul, map_one, Matrix.reindexAlgEquiv_apply]
  rw [axis_check_reindex, axis_data_reindex n q kind hq]
  change (2 : ℂ)⁻¹ •
      (1 + (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ Z1 +
        axisMat n [⟨q, kind⟩] ⊗ₖ 1 -
          ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ Z1) *
            (axisMat n [⟨q, kind⟩] ⊗ₖ 1)) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    controlledCheck_projector]
  congr 1
  exact (signed_single_eq_axis n q kind).symm

/-- The half-rotation normalization gives the addressed Z, with its sign intact. -/
theorem phaseMatrix_eq_axis (width c : Nat) :
    phaseMatrix width c = axisMat width [⟨c, .z⟩] := by
  simp only [phaseMatrix, phaseRots, seqDenote, Rot.denote, Rot.theta, RAngle.val,
    Bool.false_eq_true, ite_false, Matrix.one_mul, rotOf_pi_div_two, smul_smul]
  simp

theorem phaseMatrix_high (n : Nat) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm (phaseMatrix (n + 1) n) =
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ Z1 := by
  rw [phaseMatrix_eq_axis, axis_check_reindex]
  rfl

/-- This is a relative control-sector sign, precisely the recognizer's negative identity atom. -/
theorem phaseMatrix_high_negative (n : Nat) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm (phaseMatrix (n + 1) n) =
      controlledCheck (signedMatrix n ⟨.minus, List.replicate n .I⟩) := by
  rw [phaseMatrix_high, controlZ_eq]
  congr 1
  simp [signedMatrix, phaseScalar, pauliAt, pauliBQ, opsMat_one]

#verify_clean controlledRots_x
#verify_clean controlledRots_bounded
#verify_clean controlledRots_denote
#verify_clean controlledMatrix_projector
#verify_clean controlledMatrix_x_eq_applyMat
#verify_clean controlledMatrix_high
#verify_clean phaseMatrix_eq_axis
#verify_clean phaseMatrix_high
#verify_clean phaseMatrix_high_negative

end FormalRV.Compile.SystemPhasePrimitive
