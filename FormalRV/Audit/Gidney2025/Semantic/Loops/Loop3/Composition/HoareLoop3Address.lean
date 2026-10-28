import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3StateCore

/-!
# Packed address of the third step's two copied halves

This module relates the two copied address halves to the single packed source binder. `low`, `high` and
`packed` split and join the address, `xor_packed` shows that the source's XOR expression is exactly the
address presented to lookup, and `registers_packed_mem`, `registers_input_mem` and `registers_output_mem`
identify the source register cells with the two cascade register lists.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Address

open FormalRV.QParamSpec.BasisRail
open HoareLoop1CopyCells (wordCells)
open HoareLoop3State (registers controls address)

def low (w a : Nat) := a % 2 ^ w
def high (w a : Nat) := a / 2 ^ w
def packed (w lo hi : Nat) := lo + 2 ^ w * hi
noncomputable def copied (v : String → Nat) (x y a : Nat) :=
  xorNN (2 * v "w3") a (packed (v "w3") y x)

theorem low_lt (w a : Nat) : low w a < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem high_lt (w a : Nat) (ha : a < 2 ^ (2 * w)) : high w a < 2 ^ w := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  simpa only [show 2 * w = w + w by omega, pow_add] using ha

theorem pack_parts (w a : Nat) : packed w (low w a) (high w a) = a :=
  Nat.mod_add_div _ _

theorem packed_lt (w lo hi : Nat) (hl : lo < 2 ^ w) (hh : hi < 2 ^ w) :
    packed w lo hi < 2 ^ (2 * w) := by
  unfold packed
  rw [show 2 * w = w + w by omega, pow_add]
  nlinarith [Nat.two_pow_pos w]

theorem word_packed (base w lo hi : Nat) (hl : lo < 2 ^ w) :
    wordCells base 1 (2 * w) (packed w lo hi) =
      wordCells base 1 w lo ++ wordCells (base + w) 1 w hi := by
  unfold wordCells
  rw [show 2 * w = w + w by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi'
    have hi' := List.mem_range.mp hi'
    simp [packed, Nat.add_comm lo, Nat.testBit_two_pow_mul_add _ hl, hi']
  · apply List.map_congr_left
    intro i hi'
    simp [packed, Nat.add_comm lo, Nat.testBit_two_pow_mul_add _ hl, Nat.add_assoc]

theorem xor_packed (w a x y : Nat) (hy : y < 2 ^ w) :
    xorNN (2 * w) a (packed w y x) =
      packed w (xorNN w (low w a) y) (xorNN w (high w a) x) := by
  have hlo := xorNN_lt w (low w a) y
  have hhi := xorNN_lt w (high w a) x
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2 * w
  · rw [testBit_xorNN _ _ _ _ hi]
    unfold packed
    rw [Nat.add_comm y, Nat.testBit_two_pow_mul_add x hy i,
      Nat.add_comm (xorNN w (low w a) y), Nat.testBit_two_pow_mul_add _ hlo i]
    by_cases hlow : i < w
    · simp only [if_pos hlow, testBit_xorNN _ _ _ _ hlow]
      simp [low, Nat.testBit_mod_two_pow, hlow]
    · have hd : i - w < w := by omega
      simp only [if_neg hlow, testBit_xorNN _ _ _ _ hd, high, Nat.testBit_div_two_pow,
        Nat.sub_add_cancel (by omega : w ≤ i)]
  · have hp : 2 ^ (2 * w) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((xorNN_lt _ _ _).trans_le hp),
      Nat.testBit_eq_false_of_lt ((packed_lt w _ _ hlo hhi).trans_le hp)]

/-- Source register cells coincide with the two complete cascade register lists. -/
theorem registers_packed_mem (v : String → Nat) (x y lo hi : Nat)
    (hl : lo < 2 ^ v "w3") (p : Nat × Bool) :
    p ∈ registers v x y (packed (v "w3") lo hi) ↔
      p ∈ HoareCascadeCells.cells (HoareLoop3CopyContract.values v true) x hi ++
        HoareCascadeCells.cells (HoareLoop3CopyContract.values v false) y lo := by
  unfold registers address
  rw [word_packed _ _ _ _ hl]
  simp [controls, HoareCascadeCells.cells, HoareLoop3CopyContract.values, wordCells,
    List.mem_append, or_assoc, or_comm, or_left_comm]

theorem registers_input_mem (v : String → Nat) (x y a : Nat) (p : Nat × Bool) :
    p ∈ registers v x y a ↔
      p ∈ HoareCascadeCells.cells (HoareLoop3CopyContract.values v true) x (high (v "w3") a) ++
        HoareCascadeCells.cells (HoareLoop3CopyContract.values v false) y (low (v "w3") a) := by
  have he := registers_packed_mem v x y (low (v "w3") a) (high (v "w3") a)
    (low_lt (v "w3") a) p
  rwa [pack_parts] at he

theorem registers_output_mem (v : String → Nat) (x y a : Nat) (hy : y < 2 ^ v "w3")
    (p : Nat × Bool) : p ∈ registers v x y (copied v x y a) ↔
      p ∈ HoareCascadeCells.cells (HoareLoop3CopyContract.values v true) x
          (xorNN (v "w3") (high (v "w3") a) x) ++
        HoareCascadeCells.cells (HoareLoop3CopyContract.values v false) y
          (xorNN (v "w3") (low (v "w3") a) y) := by
  unfold copied
  rw [xor_packed _ _ _ _ hy]
  exact registers_packed_mem v x y _ _ (xorNN_lt _ _ _) p

#verify_clean xor_packed
#verify_clean registers_output_mem

end FormalRV.Audit.Gidney2025.HoareLoop3Address
