import FormalRV.Compile.CodeBlock.BlockEncodingFamily
import FormalRV.Compile.System.Protocol.SystemTensorEmbedding

/-!
# Code-block family as a little-endian register

This module flattens a uniform code-block family into the compiler's little-endian register: `index`
identifies the block space with the flat register and `wire` names the flat wire of a slot in a block. Block i
occupies bits `[width*i, width*(i+1))` (`index_digit`, `index_bit`); this numbering is proved, not supplied
with an encoder. `certificate`, `onPort` and `intertwines` lift a block encoder to the family.
-/

namespace FormalRV.Compile.BlockRegister

open BlockEncoding SystemTensorEmbedding
open scoped Matrix

def index (width : Nat) : (count : Nat) → Space (Fin (2 ^ width)) count ≃
    Fin (2 ^ (width * count))
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun x ↦ by cases x; rfl
      right_inv := fun x ↦ by
        apply Fin.ext
        have hx := x.isLt
        simp only [Nat.mul_zero, Nat.pow_zero] at hx
        exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)).symm }
  | count + 1 =>
      ((Equiv.prodCongr (Equiv.refl _) (index width count)).trans
        (paddingIndex width (width * count))).trans
          (finCongr (by simp [Nat.mul_succ, Nat.add_comm]))

def blockAt {width : Nat} : {count : Nat} → Space (Fin (2 ^ width)) count →
    Fin count → Fin (2 ^ width)
  | 0, _, i => Fin.elim0 i
  | _ + 1, state, i => Fin.cases state.1 (fun j ↦ blockAt state.2 j) i

theorem index_succ_val (width count : Nat) (head : Fin (2 ^ width))
    (tail : Space (Fin (2 ^ width)) count) :
    (index width (count + 1) (head, tail)).val =
      head.val + 2 ^ width * (index width count tail).val := by
  change (paddingIndex width (width * count) (head, index width count tail)).val = _
  exact paddingIndex_val _ _ _ _

theorem index_digit (width count : Nat) (state : Space (Fin (2 ^ width)) count)
    (port : Fin count) :
    (index width count state).val / 2 ^ (width * port.val) % 2 ^ width =
      (blockAt state port).val := by
  induction count with
  | zero => exact Fin.elim0 port
  | succ count ih =>
    rcases state with ⟨head, tail⟩
    refine Fin.cases ?_ (fun i ↦ ?_) port
    · simp [index_succ_val, blockAt, Nat.mod_eq_of_lt head.isLt]
    · have hd : (head.val + 2 ^ width * (index width count tail).val) / 2 ^ width =
          (index width count tail).val := by
        simp [Nat.add_mul_div_left, Nat.div_eq_of_lt head.isLt]
      simp only [Fin.val_succ, Nat.mul_succ, Nat.pow_add,
        Nat.mul_comm (2 ^ (width * i.val)), ← Nat.div_div_eq_div_mul]
      rw [index_succ_val, hd]
      exact ih tail i

def wire (width count : Nat) (port : Fin count) (slot : Fin width) : Fin (width * count) :=
  ⟨width * port.val + slot.val, by nlinarith [port.isLt, slot.isLt]⟩

theorem index_bit (width count : Nat) (state : Space (Fin (2 ^ width)) count)
    (port : Fin count) (slot : Fin width) :
    finFunctionFinEquiv.symm (index width count state) (wire width count port slot) =
      finFunctionFinEquiv.symm (blockAt state port) slot := by
  apply Fin.ext
  change (index width count state).val / 2 ^ (width * port.val + slot.val) % 2 =
    (blockAt state port).val / 2 ^ slot.val % 2
  rw [← index_digit width count state port]
  generalize (index width count state).val = value
  have he : width = slot.val + (width - slot.val) := by omega
  conv_rhs => rw [show 2 ^ width = 2 ^ slot.val * 2 ^ (width - slot.val) by
    rw [← Nat.pow_add, ← he]]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  · rw [Nat.pow_add, Nat.div_div_eq_div_mul]
  · exact dvd_pow_self 2 (by omega : width - slot.val ≠ 0)

noncomputable def certificate {n k : Nat}
    (c : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ k))) (count : Nat) :
    BlockEncoding.Certificate (Fin (2 ^ (n * count))) (Fin (2 ^ (k * count))) :=
  BlockEncoding.reindex (BlockEncoding.repeated c count) (index n count).symm (index k count).symm

noncomputable def onPort {width : Nat} (A : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (count : Nat) (port : Fin count) :=
  (BlockEncoding.onPort A count port).submatrix (index width count).symm (index width count).symm

theorem intertwines {n k : Nat}
    (c : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ k)))
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (a : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (h : A * c.matrix = c.matrix * a) (count : Nat) (port : Fin count) :
    onPort A count port * (certificate c count).matrix =
      (certificate c count).matrix * onPort a count port :=
  BlockEncoding.reindex_intertwines _ _ _
    (BlockEncoding.repeated_intertwines c A a h count port)
    (index n count).symm (index k count).symm

#verify_clean index_succ_val
#verify_clean index_digit
#verify_clean index_bit
#verify_clean certificate
#verify_clean intertwines

end FormalRV.Compile.BlockRegister
