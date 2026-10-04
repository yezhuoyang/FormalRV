import FormalRV.QParamPPM.PauliLadderConjugation
import FormalRV.QParamPPM.JunkForget
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryPauli

/-!
# The actual local Pauli basis changes, for an arbitrary distinct factor list

The matrices below are the products of the production emitter's H and S basis changes.
They are used to relate its parity ladder to the existing Pauli-product semantics.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.PauliBasisConjugation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.PPM.Prog
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliLadderConjugation
open FormalRV.QParamSpecPPM.GateDictionary
open Matrix

noncomputable def pre : PKind → Matrix (Fin 2) (Fin 2) ℂ
  | .x => hMatrix
  | .y => hMatrix * sdgMatrix
  | .z => 1

noncomputable def post : PKind → Matrix (Fin 2) (Fin 2) ℂ
  | .x => hMatrix
  | .y => sMatrix * hMatrix
  | .z => 1

theorem post_adjoint (k : PKind) : post k = (pre k)ᴴ := by
  cases k <;> simp [post, pre, Matrix.conjTranspose_mul, hMatrix_conjTranspose,
    ← sMatrix_conjTranspose]

theorem post_pre (k : PKind) : post k * pre k = 1 := by
  cases k with
  | x => simpa only [post, pre, σi_eq_one] using hMatrix_mul_hMatrix
  | z => simp [post, pre]
  | y =>
    have hs : sMatrix * sdgMatrix = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sMatrix, sdgMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [post, pre, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc sMatrix hMatrix hMatrix, hMatrix_mul_hMatrix, σi_eq_one,
      Matrix.mul_one, hs]

theorem post_z_pre (k : PKind) : post k * σz * pre k = pauliMatrix k := by
  cases k with
  | x => exact QuarterRotEncapsulation.hMatrix_σz_hMatrix
  | z => simp [post, pre, pauliMatrix]
  | y =>
    change sMatrix * hMatrix * σz * (hMatrix * sdgMatrix) = σy
    rw [← Matrix.mul_assoc, Matrix.mul_assoc sMatrix hMatrix σz,
      Matrix.mul_assoc sMatrix (hMatrix * σz) hMatrix,
      QuarterRotEncapsulation.hMatrix_σz_hMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sMatrix, sdgMatrix, σx, σy, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def basisPre (dim : Nat) (P : PauliProduct) : Square dim :=
  ((P.map (fun f ↦ pad_u dim f.qubit (pre f.kind))).reverse).prod

noncomputable def basisPost (dim : Nat) (P : PauliProduct) : Square dim :=
  ((P.map (fun f ↦ pad_u dim f.qubit (post f.kind))).reverse).prod

noncomputable def paulis (dim : Nat) (P : PauliProduct) : Square dim :=
  ((P.map (fun f ↦ pad_u dim f.qubit (pauliMatrix f.kind))).reverse).prod

@[simp] theorem basisPre_nil (dim : Nat) : basisPre dim [] = 1 := rfl
@[simp] theorem basisPost_nil (dim : Nat) : basisPost dim [] = 1 := rfl
@[simp] theorem paulis_nil (dim : Nat) : paulis dim [] = 1 := rfl
@[simp] theorem basisPre_cons (dim : Nat) (f : PFactor) (P : PauliProduct) :
    basisPre dim (f :: P) = basisPre dim P * pad_u dim f.qubit (pre f.kind) := by
  simp [basisPre]
@[simp] theorem basisPost_cons (dim : Nat) (f : PFactor) (P : PauliProduct) :
    basisPost dim (f :: P) = basisPost dim P * pad_u dim f.qubit (post f.kind) := by
  simp [basisPost]
@[simp] theorem paulis_cons (dim : Nat) (f : PFactor) (P : PauliProduct) :
    paulis dim (f :: P) = paulis dim P * pad_u dim f.qubit (pauliMatrix f.kind) := by
  simp [paulis]

/-- A local matrix commutes through any product on distinct other wires. -/
theorem pad_comm_product (dim q : Nat) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (P : PauliProduct) (F : PFactor → Matrix (Fin 2) (Fin 2) ℂ)
    (hq : q ∉ P.map PFactor.qubit) :
    pad_u dim q N * ((P.map (fun f ↦ pad_u dim f.qubit (F f))).reverse).prod =
      ((P.map (fun f ↦ pad_u dim f.qubit (F f))).reverse).prod * pad_u dim q N := by
  induction P with
  | nil => simp
  | cons f P ih =>
    have hs : q ≠ f.qubit ∧ q ∉ P.map PFactor.qubit := by
      simpa only [List.map_cons, List.mem_cons, not_or] using hq
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ih hs.2, Matrix.mul_assoc,
      pad_u_disjoint_comm' dim q f.qubit N (F f) hs.1, ← Matrix.mul_assoc]

theorem basisPost_adjoint (dim : Nat) (P : PauliProduct)
    (hd : (P.map PFactor.qubit).Nodup) : basisPost dim P = (basisPre dim P)ᴴ := by
  induction P with
  | nil => simp
  | cons f P ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp hd
    rw [basisPost_cons, basisPre_cons, Matrix.conjTranspose_mul, ← ih ht,
      pad_u_conjTranspose, ← post_adjoint]
    exact (pad_comm_product dim f.qubit (post f.kind) P (fun f ↦ post f.kind) hf).symm

theorem basisPost_pre (dim : Nat) (P : PauliProduct)
    (hd : (P.map PFactor.qubit).Nodup) (hw : ∀ f ∈ P, f.qubit < dim) :
    basisPost dim P * basisPre dim P = 1 := by
  induction P with
  | nil => simp
  | cons f P ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp hd
    have hcomm := pad_comm_product dim f.qubit (post f.kind) P (fun f ↦ pre f.kind) hf
    change pad_u dim f.qubit (post f.kind) * basisPre dim P =
      basisPre dim P * pad_u dim f.qubit (post f.kind) at hcomm
    rw [basisPost_cons, basisPre_cons, Matrix.mul_assoc, ← Matrix.mul_assoc _ (basisPre dim P),
      hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc (basisPost dim P) (basisPre dim P),
      ih ht (fun f hf ↦ hw f (List.mem_cons_of_mem _ hf)), Matrix.one_mul,
      pad_u_mul_pad_u, post_pre, pad_u_one (hw f List.mem_cons_self)]

/-- The emitter's whole local basis traversal turns its all-Z parity into the exact Pauli axis. -/
theorem basisPost_parity_pre (dim : Nat) (P : PauliProduct)
    (hd : (P.map PFactor.qubit).Nodup) :
    basisPost dim P * parity dim (P.map PFactor.qubit) * basisPre dim P = paulis dim P := by
  induction P with
  | nil => simp
  | cons f P ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp hd
    have hcZ : pad_u dim f.qubit (post f.kind) * parity dim (P.map PFactor.qubit) =
        parity dim (P.map PFactor.qubit) * pad_u dim f.qubit (post f.kind) := by
      simpa only [parity, List.map_map] using
        pad_comm_product dim f.qubit (post f.kind) P (fun _ ↦ σz) hf
    have hcB := pad_comm_product dim f.qubit (post f.kind * σz) P (fun f ↦ pre f.kind) hf
    change pad_u dim f.qubit (post f.kind * σz) * basisPre dim P =
      basisPre dim P * pad_u dim f.qubit (post f.kind * σz) at hcB
    rw [← pad_u_mul_pad_u] at hcB
    simp only [basisPost_cons, basisPre_cons, paulis_cons, List.map_cons, parity_cons]
    calc
      _ = (basisPost dim P * parity dim (P.map PFactor.qubit) * basisPre dim P) *
          (pad_u dim f.qubit (post f.kind) * pad_u dim f.qubit σz *
            pad_u dim f.qubit (pre f.kind)) := by
        simp only [Matrix.mul_assoc] at hcZ hcB ⊢
        rw [← Matrix.mul_assoc _ (parity dim (P.map PFactor.qubit)), hcZ]
        simp only [Matrix.mul_assoc]
        have hmove := congrArg (fun T ↦ T * pad_u dim f.qubit (pre f.kind)) hcB
        simp only [Matrix.mul_assoc] at hmove
        rw [hmove]
      _ = _ := by rw [ih ht, pad_u_mul_pad_u, pad_u_mul_pad_u, post_z_pre]

#verify_clean FormalRV.QParamPPM.PauliBasisConjugation.post_z_pre
#verify_clean FormalRV.QParamPPM.PauliBasisConjugation.basisPost_adjoint
#verify_clean FormalRV.QParamPPM.PauliBasisConjugation.basisPost_pre
#verify_clean FormalRV.QParamPPM.PauliBasisConjugation.basisPost_parity_pre

end FormalRV.QParamPPM.PauliBasisConjugation
