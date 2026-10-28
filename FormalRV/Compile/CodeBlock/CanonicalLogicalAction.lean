import FormalRV.Compile.CodeBlock.LogicalEncoderGram
import FormalRV.PauliRotation.Correctness.CCXRow

/-!
# Canonical logical matrices on little-endian labels

This module shows that the canonical logical matrices used by the certifier act on the same little-endian
bit labels used to enumerate encoder columns: `x_entry`, `z_entry` and `y_entry` give their entries, and
`mul_x`, `mul_z` and `mul_y` their action by multiplication. The bridge reuses the existing gate semantics.
-/

namespace FormalRV.Compile.CanonicalLogicalAction

open FormalRV.QParamQEC.Syntax FormalRV.PPM.Prog FormalRV.PauliRotation
open CodeInterpretation SignedPauliMatrix ExactCodeEncoder
open scoped Matrix BigOperators

theorem logical_word_axis (n : Nat) (kind : PKind) (i : Fin n) :
    signedMatrix n (logicalWord n kind i.val) = axisMat n [⟨i.val, kind⟩] := by
  simp only [signedMatrix, logicalWord, phaseScalar, one_smul, axisMat]
  congr 1
  funext q
  rw [kindFn_single]
  by_cases hq : q < n
  · by_cases hqi : q = i.val <;> cases kind <;>
      simp [pauliAt, hq, hqi, eq_comm, kindPauli, pauliBQ, pkindToBQ]
  · have hqi : q ≠ i.val := by omega
    cases kind <;> simp [pauliAt, hq, hqi, eq_comm, pauliBQ]

theorem x_entry (n : Nat) (i : Fin n) (a b : Fin (2 ^ n)) :
    exactSigned n (logicalWord n .x i.val) a b =
      if a = flipT n i.val i.isLt b then (1 : GaussianInt) else 0 := by
  apply GaussianInt.toComplex_injective
  have hm := congrFun (congrFun ((exactSigned_correct n (logicalWord n .x i.val)).trans
    (logical_word_axis n .x i)) a) b
  change GaussianInt.toComplex (exactSigned n (logicalWord n .x i.val) a b) = _ at hm
  rw [hm, axisMat_single_x_apply n i.val i.isLt]
  simp [Fin.ext_iff, flipT_val]

theorem z_entry (n : Nat) (i : Fin n) (a b : Fin (2 ^ n)) :
    exactSigned n (logicalWord n .z i.val) a b =
      if a = b then (if b.val.testBit i.val then (-1 : GaussianInt) else 1) else 0 := by
  apply GaussianInt.toComplex_injective
  have hm := congrFun (congrFun ((exactSigned_correct n (logicalWord n .z i.val)).trans
    (logical_word_axis n .z i)) a) b
  change GaussianInt.toComplex (exactSigned n (logicalWord n .z i.val) a b) = _ at hm
  rw [hm, axisMat_single_z_apply n i.val i.isLt]
  by_cases hab : a = b <;> cases hb : b.val.testBit i.val <;> simp [Fin.val_inj, hab]

theorem y_entry (n : Nat) (i : Fin n) (a b : Fin (2 ^ n)) :
    exactSigned n (logicalWord n .y i.val) a b =
      if a = flipT n i.val i.isLt b then
        (if b.val.testBit i.val then -(⟨0, 1⟩ : GaussianInt) else ⟨0, 1⟩) else 0 := by
  apply GaussianInt.toComplex_injective
  have hm := congrFun (congrFun ((exactSigned_correct n (logicalWord n .y i.val)).trans
    (logical_word_axis n .y i)) a) b
  change GaussianInt.toComplex (exactSigned n (logicalWord n .y i.val) a b) = _ at hm
  rw [hm, axisMat_single_y_apply n i.val i.isLt]
  by_cases hab : a = flipT n i.val i.isLt b <;> cases hb : b.val.testBit i.val <;>
    simp [Fin.ext_iff, flipT_val] at hab <;>
    simp [hab, Fin.ext_iff, flipT_val, GaussianInt.toComplex, Zsqrtd.lift]

theorem mul_x {P : Type*} (n : Nat) (i : Fin n) (A : Matrix P (Fin (2 ^ n)) GaussianInt)
    (a : P) (b : Fin (2 ^ n)) :
    (A * exactSigned n (logicalWord n .x i.val)) a b = A a (flipT n i.val i.isLt b) := by
  simp only [Matrix.mul_apply, x_entry]
  simp

theorem mul_z {P : Type*} (n : Nat) (i : Fin n) (A : Matrix P (Fin (2 ^ n)) GaussianInt)
    (a : P) (b : Fin (2 ^ n)) :
    (A * exactSigned n (logicalWord n .z i.val)) a b =
      A a b * (if b.val.testBit i.val then (-1 : GaussianInt) else 1) := by
  simp only [Matrix.mul_apply, z_entry]
  simp

theorem mul_y {P : Type*} (n : Nat) (i : Fin n) (A : Matrix P (Fin (2 ^ n)) GaussianInt)
    (a : P) (b : Fin (2 ^ n)) :
    (A * exactSigned n (logicalWord n .y i.val)) a b =
      A a (flipT n i.val i.isLt b) *
        (if b.val.testBit i.val then -(⟨0, 1⟩ : GaussianInt) else ⟨0, 1⟩) := by
  simp only [Matrix.mul_apply, y_entry]
  simp

#verify_clean logical_word_axis
#verify_clean x_entry
#verify_clean z_entry
#verify_clean y_entry
#verify_clean mul_x
#verify_clean mul_z
#verify_clean mul_y

end FormalRV.Compile.CanonicalLogicalAction
