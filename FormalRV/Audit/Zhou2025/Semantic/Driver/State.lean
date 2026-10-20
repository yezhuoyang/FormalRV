import FormalRV.Audit.Zhou2025.Semantic.Driver.MulFrame
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Reference

/-!
# The recycled-window driver's words

Zhou's driver keeps GE2021's two runway registers on `[pb, pb + PL)` and `[wb, wb + PL)`, the
window wires on `[xw, xw + wE)`, the control set and the readout's records on `[R0, R0 + nE)`:
its words are the shared recycled-window words (`Semiclassical.qpeWord`) with the control as the
constant (`zhWord`, `zh_layout`).

Here, GE2021's multiplication row on these words: it admits them (`zhWord_pre`, `zhWord_cells`)
and moves their registers by its `rmPN`/`rmWN` (`zhWord_mult`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Zhou2025.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open GEWordContract (setRegN getRegN testBit_setRegN Cells)
open GERunway (rmPN rmWN rmQN mrClrN mrPreN rm_bounds)
open FormalRV.Audit.Shared.Semiclassical (qpeWord qpeWord_bit QPELayout)

/-- Zhou's word: the two registers, the window wires `a`, the control and the records `r`. -/
abbrev zhWord (pb wb xw wE ctrl PL R0 nE : Nat) (regs : Nat × Nat) (a r : Nat) : Nat :=
  qpeWord (2 ^ ctrl) pb wb PL xw wE R0 nE regs a r

section Words

variable {pb wb xw wE ctrl PL R0 nE : Nat}

theorem zhWord_bit (regs : Nat × Nat) (a r q : Nat) :
    (zhWord pb wb xw wE ctrl PL R0 nE regs a r).testBit q =
      if R0 ≤ q ∧ q < R0 + nE then r.testBit (q - R0)
      else if xw ≤ q ∧ q < xw + wE then a.testBit (q - xw)
      else if wb ≤ q ∧ q < wb + PL then regs.2.testBit (q - wb)
      else if pb ≤ q ∧ q < pb + PL then regs.1.testBit (q - pb) else decide (ctrl = q) := by
  rw [qpeWord_bit, Nat.testBit_two_pow]

/-- Zhou's bands are disjoint. -/
theorem zh_layout (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw) (hxc : xw + wE ≤ ctrl)
    (hcR : ctrl < R0) : QPELayout pb wb PL xw wE R0 nE :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- ★ **The multiplication's row admits the driver's words**: their carries, lookup-output area,
zones and record band are clear and the control is set. -/
theorem zhWord_pre {P L ob az nZ cb nR : Nat} (hPL : PL = P * L)
    (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob) (hoz : ob + P * (L + 1) ≤ az)
    (hzx : az + nZ ≤ xw) (hxc : xw + wE ≤ ctrl) (hcc : ctrl < cb) (hcR : cb + nR ≤ R0)
    (regs : Nat × Nat) (a r : Nat) :
    mrPreN P L pb wb ob az nZ ctrl cb nR (zhWord pb wb xw wE ctrl PL R0 nE regs a r) =
      zhWord pb wb xw wE ctrl PL R0 nE regs a r := by
  subst hPL
  have hPL1 : P * (L + 1) = P * L + P := by ring
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [mrPreN, mrClrN, testBit_setRegN, zhWord_bit, Nat.zero_testBit, Nat.testBit_one_zero]
  split_ifs <;> first | rfl | omega | (simp_all; omega) | simp_all

/-- ★ **The multiplication by window `m` on a driver word**: the registers become GE2021's
`rmPN`/`rmWN` of the window's bits; every other wire is kept, its record band cleared. -/
theorem zhWord_mult (T : Nat → Nat) {P G L ob az nZ cb nR wM m nW tSize : Nat} (hPL : PL = P * L)
    (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob) (hoz : ob + P * (L + 1) ≤ az)
    (hzx : az + nZ ≤ xw) (hxc : xw + wE ≤ ctrl) (hcc : ctrl < cb) (hcR : cb + nR ≤ R0)
    (regs : Nat × Nat) (h1 : regs.1 < 2 ^ PL) (h2 : regs.2 < 2 ^ PL) (a r : Nat)
    (ha : a < 2 ^ wE) :
    setRegN (rmQN T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM
        (zhWord pb wb xw wE ctrl PL R0 nE regs a r)) cb nR 0 =
      zhWord pb wb xw wE ctrl PL R0 nE
        (rmPN T P G L wE wM regs.1 regs.2 a m nW tSize,
          rmWN T P G L wE wM regs.1 regs.2 a m nW tSize) a r := by
  subst hPL
  have hPL1 : P * (L + 1) = P * L + P := by ring
  have hL1 : P * L ≤ P * (L + 1) := Nat.mul_le_mul_left P (Nat.le_succ L)
  obtain ⟨g1, g2⟩ := FormalRV.Audit.Shared.Semiclassical.qpeWord_regs (K := 2 ^ ctrl)
    (zh_layout (PL := P * L) (R0 := R0) (nE := nE) (le_trans (Nat.add_le_add_left hL1 _) hpw)
      (le_trans (Nat.add_le_add_left hL1 _) (le_trans hwo (le_trans (Nat.le_add_right _ _)
        (le_trans hoz (le_trans (Nat.le_add_right _ _) hzx))))) hxc (by omega)) regs h1 h2 a r
  have g3 : getRegN (zhWord pb wb xw wE ctrl (P * L) R0 nE regs a r) xw wE = a := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [GEWordContract.testBit_getRegN, zhWord_bit]
    by_cases hi : i < wE
    · rw [decide_eq_true hi, Bool.true_and, if_neg (by omega), if_pos ⟨by omega, by omega⟩,
        Nat.add_sub_cancel_left]
    · rw [decide_eq_false hi, Bool.false_and]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  have b1 := (rm_bounds T P G L wE wM regs.1 regs.2 a m nW tSize).1
  have b2 := (rm_bounds T P G L wE wM regs.1 regs.2 a m nW tSize).2
  unfold rmQN
  rw [g1, g2, g3]
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [mrClrN, testBit_setRegN, zhWord_bit, Nat.zero_testBit, Nat.testBit_one_zero]
  split_ifs <;> first | rfl | omega | (simp_all; omega) | simp_all

/-- ★ **The driver's words are admitted by the multiplication of any window.** -/
theorem zhWord_cells {P L ob az nZ cb nR : Nat} (hPL : PL = P * L)
    (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob) (hoz : ob + P * (L + 1) ≤ az)
    (hzx : az + nZ ≤ xw) (hxc : xw + wE ≤ ctrl) (hcc : ctrl < cb) (hcR : cb + nR ≤ R0)
    (regs : Nat × Nat) (a r : Nat) :
    Cells (mulCells P L pb wb ob az nZ ctrl cb nR) (zhWord pb wb xw wE ctrl PL R0 nE regs a r) := by
  subst hPL
  have hPL1 : P * (L + 1) = P * L + P := by ring
  rw [mulCells_iff]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩ <;>
    rw [zhWord_bit] <;> split_ifs <;> first | rfl | omega | (simp; omega) | simp

end Words

#verify_clean zhWord_bit
#verify_clean zhWord_pre
#verify_clean zhWord_mult
#verify_clean zhWord_cells

end FormalRV.Audit.Zhou2025.Driver
