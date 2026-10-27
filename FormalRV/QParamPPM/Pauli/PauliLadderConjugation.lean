import FormalRV.QParamPPM.LadderConjugation
import FormalRV.Verifier.ProofGate

/-!
# Arbitrary-length parity ladders

The two-rung theorem is extended by list induction. These are products of the existing CNOT
matrices, in the exact forward/reverse orders emitted by `measPCircAtWire`; no new quantum
semantics is introduced. The later Pauli-basis bridge can reuse this for any symbolic axis length.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.PauliLadderConjugation

open FormalRV.Framework
open FormalRV.QParamPPM.LadderConjugation
open Matrix

/-- The forward traversal: later CNOTs multiply on the left. -/
noncomputable def ladder (dim M : Nat) (qs : List Nat) : Square dim :=
  ((qs.map (fun q ↦ ueval_cnot dim q M)).reverse).prod

/-- The reverse traversal emitted after measurement. -/
noncomputable def unladder (dim M : Nat) (qs : List Nat) : Square dim :=
  (qs.map (fun q ↦ ueval_cnot dim q M)).prod

/-- The accumulated data parity, in the order delivered by conjugating the forward ladder. -/
noncomputable def parity (dim : Nat) (qs : List Nat) : Square dim :=
  ((qs.map (fun q ↦ pad_u dim q σz)).reverse).prod

@[simp] theorem ladder_nil (dim M : Nat) : ladder dim M [] = 1 := rfl
@[simp] theorem unladder_nil (dim M : Nat) : unladder dim M [] = 1 := rfl
@[simp] theorem parity_nil (dim : Nat) : parity dim [] = 1 := rfl

@[simp] theorem ladder_cons (dim M q : Nat) (qs : List Nat) :
    ladder dim M (q :: qs) = ladder dim M qs * ueval_cnot dim q M := by
  simp [ladder]

@[simp] theorem unladder_cons (dim M q : Nat) (qs : List Nat) :
    unladder dim M (q :: qs) = ueval_cnot dim q M * unladder dim M qs := rfl

@[simp] theorem parity_cons (dim q : Nat) (qs : List Nat) :
    parity dim (q :: qs) = parity dim qs * pad_u dim q σz := by
  simp [parity]

/-- A data parity on untouched controls commutes past the next CNOT. -/
theorem cnot_comm_parity (dim q M : Nat) (qs : List Nat)
    (hq : q ∉ qs) (hM : M ∉ qs) :
    ueval_cnot dim q M * parity dim qs = parity dim qs * ueval_cnot dim q M := by
  induction qs with
  | nil => simp
  | cons w ws ih =>
    have hqw : w ≠ q := by simp only [List.mem_cons, not_or] at hq; exact Ne.symm hq.1
    have hMw : w ≠ M := by simp only [List.mem_cons, not_or] at hM; exact Ne.symm hM.1
    have hc : pad_u dim w σz * ueval_cnot dim q M =
        ueval_cnot dim q M * pad_u dim w σz :=
      pad_u_pad_ctrl_disjoint_comm dim w q M σz σx hqw hMw
    rw [parity_cons, ← Matrix.mul_assoc, ih (by simp_all) (by simp_all),
      Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc]

/-- Undoing the complete emitted ladder returns the measurement ancilla exactly. -/
theorem unladder_ladder (dim M : Nat) (qs : List Nat) (hM : M < dim)
    (hq : ∀ q ∈ qs, q < dim ∧ q ≠ M) :
    unladder dim M qs * ladder dim M qs = 1 := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have h := hq q List.mem_cons_self
    simp only [unladder_cons, ladder_cons]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (unladder dim M qs),
      ih (fun q hmem ↦ hq q (List.mem_cons_of_mem _ hmem)),
      Matrix.one_mul, cnot_involutive dim q M h.1 hM h.2]

/-- The actual forward/reverse CNOT product measures the product of every data Z factor.
The proof is independent of the number of controls, their values, and any surrounding loop. -/
theorem ladder_conj_z (dim M : Nat) (qs : List Nat) (hM : M < dim)
    (hqs : qs.Nodup) (hq : ∀ q ∈ qs, q < dim ∧ q ≠ M) :
    unladder dim M qs * pad_u dim M σz * ladder dim M qs =
      parity dim qs * pad_u dim M σz := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have h := hq q List.mem_cons_self
    have ht := hqs.of_cons
    have hqtail := (List.nodup_cons.mp hqs).1
    have hMtail : M ∉ qs := by
      intro hm
      exact (hq M (List.mem_cons_of_mem _ hm)).2 rfl
    simp only [unladder_cons, ladder_cons, parity_cons]
    calc
      _ = ueval_cnot dim q M *
          (unladder dim M qs * pad_u dim M σz * ladder dim M qs) *
            ueval_cnot dim q M := by simp only [Matrix.mul_assoc]
      _ = ueval_cnot dim q M * (parity dim qs * pad_u dim M σz) *
            ueval_cnot dim q M := by
          rw [ih ht (fun q hm ↦ hq q (List.mem_cons_of_mem _ hm))]
      _ = parity dim qs * (ueval_cnot dim q M * pad_u dim M σz *
            ueval_cnot dim q M) := by
          rw [← Matrix.mul_assoc, cnot_comm_parity dim q M qs hqtail hMtail]
          simp only [Matrix.mul_assoc]
      _ = parity dim qs * (pad_u dim q σz * pad_u dim M σz) := by
          rw [cnot_conj_padZ dim q M h.1 hM h.2]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- The corresponding measurement projector is the parity projector, for either outcome. -/
theorem ladder_conj_proj (dim M : Nat) (qs : List Nat) (hM : M < dim)
    (hqs : qs.Nodup) (hq : ∀ q ∈ qs, q < dim ∧ q ≠ M) (b : Bool) :
    unladder dim M qs * BaseUCom.proj M dim b * ladder dim M qs =
      (2 : ℂ)⁻¹ • (1 + signOf b • (parity dim qs * pad_u dim M σz)) := by
  rw [proj_eq_half dim M hM b]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one]
  rw [unladder_ladder dim M qs hM hq, ladder_conj_z dim M qs hM hqs hq]
  simp only [one_div]

#verify_clean FormalRV.QParamPPM.PauliLadderConjugation.cnot_comm_parity
#verify_clean FormalRV.QParamPPM.PauliLadderConjugation.unladder_ladder
#verify_clean FormalRV.QParamPPM.PauliLadderConjugation.ladder_conj_z
#verify_clean FormalRV.QParamPPM.PauliLadderConjugation.ladder_conj_proj

end FormalRV.QParamPPM.PauliLadderConjugation
