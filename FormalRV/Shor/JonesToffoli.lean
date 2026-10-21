import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Verifier.ProofGate

/-!
# Jones's four-T measured Toffoli

The compute prefix prepares the AND of two controls in a clean scratch wire.
Copying that bit to the target and using the existing measured AND uncompute
gives the exact coherent Toffoli channel, with the scratch wire reset.  The
measurement is internal to this channel.  This file does not certify the OCaml
helper's allocation, its translation to QPPM, or a physical implementation.
-/

namespace FormalRV.Shor.JonesToffoli

set_option autoImplicit false

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.Shor.MeasuredANDUncompute

noncomputable section

/-- The four phase gates and three intervening CNOTs. -/
def middle {dim : Nat} (a b c : Nat) : BaseUCom dim :=
  UCom.seq (BaseUCom.T c)
    (UCom.seq (BaseUCom.CNOT b c)
      (UCom.seq (BaseUCom.TDAG c)
        (UCom.seq (BaseUCom.CNOT a c)
          (UCom.seq (BaseUCom.T c)
            (UCom.seq (BaseUCom.CNOT b c) (BaseUCom.TDAG c))))))

/-- The clean-ancilla AND computation, in chronological order. -/
def compute {dim : Nat} (a b c : Nat) : BaseUCom dim :=
  UCom.seq (BaseUCom.H c)
    (UCom.seq (middle a b c)
      (UCom.seq (BaseUCom.H c) (BaseUCom.SDAG c)))

theorem middle_basis {dim : Nat} (a b c : Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hac : a ≠ c) (hbc : b ≠ c) (f : Nat → Bool) :
    uc_eval (middle a b c : BaseUCom dim) * f_to_vec dim f =
      (if f a && f b then (if f c then Complex.I else -Complex.I) else 1) •
        f_to_vec dim (update f c (xor (f c) (f a))) := by
  simp only [middle, uc_eval_seq, Matrix.mul_assoc,
    f_to_vec_T_uc_eval dim c hc, f_to_vec_TDAG_uc_eval dim c hc,
    f_to_vec_CNOT_proved dim a c _ ha hc hac,
    f_to_vec_CNOT_proved dim b c _ hb hc hbc,
    Matrix.mul_smul, update_idem, update_eq,
    update_neq _ c a _ hac, update_neq _ c b _ hbc, smul_smul]
  cases f a <;> cases f b <;> cases f c <;>
    simp [← pow_two, exp_pi4_pow_two_eq_I,
      exp_neg_pi4_pow_two_eq_neg_I, exp_pi4_mul_exp_neg_pi4,
      exp_neg_pi4_mul_exp_pi4]

/-- The compute prefix has no input-dependent phase on a clean scratch wire. -/
theorem compute_basis {dim : Nat} (a b c : Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hac : a ≠ c) (hbc : b ≠ c) (f : Nat → Bool) (hf : f c = false) :
    uc_eval (compute a b c : BaseUCom dim) * f_to_vec dim f =
      f_to_vec dim (update f c (f a && f b)) := by
  simp only [compute, uc_eval_seq, Matrix.mul_assoc,
    f_to_vec_H_uc_eval dim c hc, Matrix.mul_add, Matrix.mul_smul,
    middle_basis a b c ha hb hc hac hbc,
    f_to_vec_SDAG_uc_eval dim c hc, update_idem, update_eq,
    update_neq _ c a _ hac, update_neq _ c b _ hbc, hf]
  cases f a <;> cases f b <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      one_mul, neg_mul, neg_smul, smul_add, smul_neg, smul_smul] <;>
    match_scalars <;> ring_nf <;>
    norm_num [← Complex.ofReal_pow, Real.sq_sqrt, Complex.I_sq]

/-- Copy the computed AND to an arbitrary target, then erase the scratch by
the exact two-branch Clifford measurement correction. -/
def command (dim a b t c : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (UCom.seq (compute a b c) (BaseUCom.CNOT c t)))
    (measANDUncompute dim a b c)

/-- Exact coherent action, including arbitrary spectator wires. The scratch
starts and ends in zero; the only changed data bit is the Toffoli target. -/
theorem channel {dim : Nat} {ι : Type*} (a b t c : Nat)
    (ha : a < dim) (hb : b < dim) (ht : t < dim) (hc : c < dim)
    (hab : a ≠ b) (hat : a ≠ t) (hac : a ≠ c)
    (hbt : b ≠ t) (hbc : b ≠ c) (hct : c ≠ t)
    (s : Finset ι) (α : ι → ℂ) (f : ι → Nat → Bool)
    (hf : ∀ i ∈ s, f i c = false) :
    c_eval (command dim a b t c)
        ((∑ i ∈ s, α i • f_to_vec dim (f i)) *
          (∑ i ∈ s, α i • f_to_vec dim (f i))ᴴ) =
      (∑ i ∈ s, α i • f_to_vec dim
        (update (f i) t (xor (f i t) (f i a && f i b)))) *
      (∑ i ∈ s, α i • f_to_vec dim
        (update (f i) t (xor (f i t) (f i a && f i b))))ᴴ := by
  let g := fun i => update (update (f i) c (f i a && f i b)) t
    (xor (f i t) (f i a && f i b))
  have hprefix : uc_eval (UCom.seq (compute a b c) (BaseUCom.CNOT c t) : BaseUCom dim) *
      (∑ i ∈ s, α i • f_to_vec dim (f i)) =
      ∑ i ∈ s, α i • f_to_vec dim (g i) := by
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.mul_smul, uc_eval_seq_mul,
      compute_basis a b c ha hb hc hac hbc (f i) (hf i hi),
      f_to_vec_CNOT_proved dim c t _ hc ht hct]
    simp only [update_eq, update_neq _ c t _ (Ne.symm hct)]
    rfl
  have hand : ∀ i ∈ s, g i c = (g i a && g i b) := by
    intro i _
    simp [g, update, hac, hbc, hat, hbt, hct]
  have hclean : ∀ i ∈ s, update (g i) c false =
      update (f i) t (xor (f i t) (f i a && f i b)) := by
    intro i hi
    dsimp [g]
    rw [update_comm _ t c _ _ (Ne.symm hct), update_idem,
      ← hf i hi, update_self]
  rw [command, c_eval_useq, c_eval_embedU, conj_outer_product, hprefix,
    measANDUncompute_perfect a b c ha hb hc hab hac hbc s α g hand]
  have hsum : (∑ i ∈ s, α i • f_to_vec dim (update (g i) c false)) =
      ∑ i ∈ s, α i • f_to_vec dim
        (update (f i) t (xor (f i t) (f i a && f i b))) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [hclean i hi]
  rw [hsum]

#verify_clean middle_basis
#verify_clean compute_basis
#verify_clean channel

end
end FormalRV.Shor.JonesToffoli
