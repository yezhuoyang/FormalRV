import FormalRV.Compile.System.Protocol.SystemPrimitive
import FormalRV.Core.PadAction.PadActionComposite.SevenTPhaseCancellation
import FormalRV.PPM.Rules.CliffordConj

/-!
# Phase-correct local Clifford rules for the encoded-state preparer

This module gives phase-correct local Clifford rules for the encoded-state preparer. The existing
extraction CNOT rule intentionally omits phases outside its restricted observable class; the tables
`single` (over the gates `Single`) and `cnot` retain those phases and are checked against the existing
physical gate matrices (`gate`, `cx`, `pair`) by `single_dagger`, `single_conjugation` and
`cnot_conjugation`. They are local matrix lemmas, not a replacement circuit interpreter or a
whole-compiler certificate.
-/

namespace FormalRV.Compile.SignedEncoderPrimitives

open FormalRV.PPM.PauliSem
open Matrix FormalRV.Core FormalRV.PPM
open SignedPauliMatrix
open scoped Kronecker

inductive Single where
  | h | s | sdg | x
  deriving DecidableEq, BEq, Repr

def inverse : Single → Single
  | .h => .h | .s => .sdg | .sdg => .s | .x => .x

noncomputable def gate : Single → Matrix (Fin 2) (Fin 2) ℂ
  | .h => hMatrix | .s => sMatrix | .sdg => sdagMatrix | .x => σx

noncomputable def pauli (p : PauliSem.Pauli) : Matrix (Fin 2) (Fin 2) ℂ := (pauliBQ p).toMatrix

def single : Single → PauliSem.Pauli → Phase × PauliSem.Pauli
  | .h, .X => (.plus, .Z)
  | .h, .Z => (.plus, .X)
  | .h, .Y => (.minus, .Y)
  | .s, .X => (.plus, .Y)
  | .s, .Y => (.minus, .X)
  | .sdg, .X => (.minus, .Y)
  | .sdg, .Y => (.plus, .X)
  | .x, .Y => (.minus, .Y)
  | .x, .Z => (.minus, .Z)
  | _, p => (.plus, p)

/-- This extends the existing symplectic update with its full CNOT sign. -/
def cnot (control target : PauliSem.Pauli) : Phase × PauliSem.Pauli × PauliSem.Pauli :=
  let (xc, zc) := CliffordConj.toSym control
  let (xt, zt) := CliffordConj.toSym target
  (if xc && zt && !(xor xt zc) then .minus else .plus,
    CliffordConj.ofSym (xc, xor zc zt), CliffordConj.ofSym (xor xt xc, zt))

/-- The established canonical control occupies the second tensor factor. -/
noncomputable def pair (control target : PauliSem.Pauli) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauli target ⊗ₖ pauli control

noncomputable def cx : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  FormalRV.QEC.Semantics.CanonicalSurgery.controlledCheck (pauli .X)

theorem single_dagger (g : Single) : (gate g)ᴴ = gate (inverse g) := by
  cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gate, inverse, hMatrix, sMatrix, sdagMatrix, σx, Matrix.conjTranspose_apply]

theorem single_conjugation (g : Single) (p : PauliSem.Pauli) :
    gate g * pauli p * (gate g)ᴴ =
      phaseScalar (single g p).1 • pauli (single g p).2 := by
  rw [single_dagger]
  cases g with
  | h =>
    cases p with
    | I =>
      have identity : pauli .I = 1 := FormalRV.PPM.Pauli.toMatrix_I_eq_one
      simpa [gate, inverse, single, phaseScalar, identity, σi_eq_one] using! hMatrix_mul_hMatrix
    | X => simpa [gate, inverse, single, pauli, pauliBQ, phaseScalar,
        FormalRV.PPM.Pauli.toMatrix, σx, σy, σz] using! hMatrix_σx_hMatrix
    | Y => simpa [gate, inverse, single, pauli, pauliBQ, phaseScalar,
        FormalRV.PPM.Pauli.toMatrix, σx, σy, σz] using! hMatrix_σy_hMatrix
    | Z => simpa [gate, inverse, single, pauli, pauliBQ, phaseScalar,
        FormalRV.PPM.Pauli.toMatrix, σx, σy, σz] using! hMatrix_σz_hMatrix
  | s =>
    cases p with
    | I =>
      have identity : pauli .I = 1 := FormalRV.PPM.Pauli.toMatrix_I_eq_one
      simpa [gate, inverse, single, phaseScalar, identity, σi_eq_one] using! sMatrix_mul_sdagMatrix
    | X => simpa [gate, inverse, single, pauli, pauliBQ, phaseScalar,
        FormalRV.PPM.Pauli.toMatrix, σx, σy, σz] using! sMatrix_σx_sdagMatrix
    | Y => simpa [gate, inverse, single, pauli, pauliBQ, phaseScalar,
        FormalRV.PPM.Pauli.toMatrix, σx, σy, σz] using! sMatrix_σy_sdagMatrix
    | Z => simpa [gate, inverse, single, pauli, pauliBQ, phaseScalar,
        FormalRV.PPM.Pauli.toMatrix, σx, σy, σz] using! sMatrix_σz_sdagMatrix
  | sdg =>
    cases p with
    | I =>
      have identity : pauli .I = 1 := FormalRV.PPM.Pauli.toMatrix_I_eq_one
      simpa [gate, inverse, single, phaseScalar, identity, σi_eq_one] using! sdagMatrix_mul_sMatrix
    | X => simpa [gate, inverse, single, pauli, pauliBQ, phaseScalar,
        FormalRV.PPM.Pauli.toMatrix, σx, σy, σz] using! sdagMatrix_σx_sMatrix
    | Y => simpa [gate, inverse, single, pauli, pauliBQ, phaseScalar,
        FormalRV.PPM.Pauli.toMatrix, σx, σy, σz] using! sdagMatrix_σy_sMatrix
    | Z => simpa [gate, inverse, single, pauli, pauliBQ, phaseScalar,
        FormalRV.PPM.Pauli.toMatrix, σx, σy, σz] using! sdagMatrix_σz_sMatrix
  | x =>
    cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [gate, inverse, single, pauli, pauliBQ, FormalRV.PPM.Pauli.toMatrix,
        phaseScalar, σx, Matrix.mul_fin_two]

set_option maxHeartbeats 2000000 in
theorem cnot_conjugation (control target : PauliSem.Pauli) :
    cx * pair control target * cxᴴ =
      phaseScalar (cnot control target).1 • pair (cnot control target).2.1
        (cnot control target).2.2 := by
  cases control <;> cases target <;>
    ext ⟨i, a⟩ ⟨j, b⟩ <;> fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [cx, pair, cnot, CliffordConj.toSym, CliffordConj.ofSym, pauli, pauliBQ,
      FormalRV.PPM.Pauli.toMatrix, phaseScalar,
      FormalRV.QEC.Semantics.CanonicalSurgery.controlledCheck,
      FormalRV.QEC.Semantics.Instr.projHalf_Z1_false, FormalRV.QEC.Semantics.Instr.projHalf_Z1_true,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]

#verify_clean single_dagger
#verify_clean single_conjugation
#verify_clean cnot_conjugation

end FormalRV.Compile.SignedEncoderPrimitives
