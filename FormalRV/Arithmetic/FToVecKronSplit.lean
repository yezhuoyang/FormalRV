/-
  FormalRV.Framework — FToVecKronSplit: the reusable BIT-VECTOR TENSOR SPLIT for basis states.  `funbool_to_nat`
  is MSB-first (bit `0` is the high bit), and `kron_vec_combine j k = j·2^b + k` (high index `j`, low index `k`),
  so a `(a+b)`-bit basis state factors as the high `a` bits ⊗ the low `b` bits:

      f_to_vec (a+b) f = kron_vec (f_to_vec a f) (f_to_vec b (f ∘ (a+·))).

  This is the missing general lemma the two-register QFT bridge needs (only the basis-index case
  `kron_vec_basis_eq_basis_combine` existed before).  Reuse-only: `funbool_to_nat(_lt)`, `kron_vec_combine`,
  `kron_vec_basis_eq_basis_combine`.  No sorry / new axioms / native_decide.
-/
import FormalRV.QPE.PhaseKickback.ShiftedCascade
import FormalRV.Verifier.ProofGate

namespace FormalRV.Framework

open FormalRV.SQIRPort (kron_vec_basis_eq_basis_combine)

/-- **`funbool_to_nat` splits at any cut** (MSB-first): the first `a` bits contribute the high part
    (weight `2^b`), the next `b` bits the low part. -/
theorem funbool_to_nat_block_split (a b : Nat) (f : Nat → Bool) :
    funbool_to_nat (a + b) f
      = funbool_to_nat a f * 2 ^ b + funbool_to_nat b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [funbool_to_nat]
  | succ b ih =>
      have hab : a + (b + 1) = (a + b) + 1 := by ring
      rw [hab]
      simp only [funbool_to_nat]
      rw [ih, pow_succ]
      ring

/-- **★ Bit-vector tensor split for basis states.**  `f_to_vec (a+b) f = kron_vec (f_to_vec a f)
    (f_to_vec b (f ∘ (a+·)))` — the high `a` bits control register ⊗ the low `b` bits data register. -/
theorem f_to_vec_kron_split (a b : Nat) (f : Nat → Bool) :
    f_to_vec (a + b) f = kron_vec (f_to_vec a f) (f_to_vec b (fun j => f (a + j))) := by
  rw [show f_to_vec a f
        = basis_vector (2 ^ a) (⟨funbool_to_nat a f, funbool_to_nat_lt a f⟩ : Fin (2 ^ a)).val from rfl,
      show f_to_vec b (fun j => f (a + j))
        = basis_vector (2 ^ b)
            (⟨funbool_to_nat b (fun j => f (a + j)), funbool_to_nat_lt b _⟩ : Fin (2 ^ b)).val from rfl,
      kron_vec_basis_eq_basis_combine]
  unfold f_to_vec
  congr 1
  exact funbool_to_nat_block_split a b f

#verify_clean FormalRV.Framework.funbool_to_nat_block_split
#verify_clean FormalRV.Framework.f_to_vec_kron_split

end FormalRV.Framework
