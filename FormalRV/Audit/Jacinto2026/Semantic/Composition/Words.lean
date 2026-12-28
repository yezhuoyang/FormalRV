import FormalRV.Audit.Jacinto2026.Semantic.Composition.Requires
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Semiclassical.Reference

/-!
# The multiplication of window `k`, at one runway piece

Jacinto's windowed multiplication (`jcMultiplication` after its Hadamards: the two
`jcMultiplyAdd` passes) is GE2021's runway multiplication at one piece of `L = jL` wires: pass 0
adds into the register `(k + 1) mod 2` selects and pass 1 into the other, the registers on
`[aB, aB + L)` and `[bB, bB + L)` becoming `rmPN`/`rmWN` at `P = 1` (`jcMulOut`).  Its scratch,
the carries and the lookup output on `[sB, sB + nS)`, and the window's record band
`[rB, rB + nR)` are clear on input (`jcMulPre`, `jcClearCells`) and cleared on output.

For the window loop: an admitted word is a fixed point of the input map (`jcClearCells_pre`); the
output agrees with the input off the wires it writes (`jcMulOut_off`), commutes with clearing
wires it neither reads nor writes (`jcMulOut_clrN`) and clears its record band
(`jcMulOut_band`); on the recycled-window words it moves the registers by `rmPN`/`rmWN`
(`jcMul_word`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Audit.Shared.WordContract (setRegN getRegN testBit_setRegN Cells clrN testBit_clrN)
open FormalRV.Audit.Shared.Runway (rmPN rmWN rm_bounds)
open FormalRV.Audit.SharedGadgets.FullState (cells_zeroBand cells_append)
open FormalRV.QParamSpec.Hoare (zeroBandCells)
open FormalRV.Audit.Shared.Semiclassical (qpeWord qpeWord_bit QPELayout qpeWord_regs qpeWord_win)

section Frame

variable (T : Nat → Nat) (G L aB bB xw wE wM nW tSize k sB nS rB nR : Nat)

/-- The words the multiplication and the coset initialiser admit: the scratch and a record band
clear. -/
def jcClearCells : List (Nat × Bool) := zeroBandCells sB nS ++ zeroBandCells rB nR

/-- The multiplication's input map: its scratch and its record band cleared. -/
def jcMulPre (z : Nat) : Nat := setRegN (setRegN z sB nS 0) rB nR 0

/-- **The multiplication by window `k`, at one runway piece**: the registers become GE2021's
`rmPN`/`rmWN` of the window wires' value; the scratch and the record band are cleared. -/
def jcMulOut (z : Nat) : Nat :=
  setRegN (setRegN (setRegN (setRegN z sB nS 0) aB L
      (rmPN T 1 G L wE wM (getRegN z aB L) (getRegN z bB L) (getRegN z xw wE) k nW tSize))
    bB L (rmWN T 1 G L wE wM (getRegN z aB L) (getRegN z bB L) (getRegN z xw wE) k nW tSize))
    rB nR 0

/-- The wires the multiplication writes: the two registers, the scratch, the record band. -/
def JcMulWrites (w : Nat) : Prop :=
  (aB ≤ w ∧ w < aB + L) ∨ (bB ≤ w ∧ w < bB + L) ∨ (sB ≤ w ∧ w < sB + nS) ∨
    (rB ≤ w ∧ w < rB + nR)

variable {T G L aB bB xw wE wM nW tSize k sB nS rB nR}

theorem jcClearCells_iff (x : Nat) :
    Cells (jcClearCells sB nS rB nR) x ↔
      (∀ i < nS, x.testBit (sB + i) = false) ∧ (∀ i < nR, x.testBit (rB + i) = false) := by
  simp only [jcClearCells, cells_append, cells_zeroBand]

/-- An admitted word is a fixed point of the multiplication's input map. -/
theorem jcClearCells_pre (x : Nat) (hx : Cells (jcClearCells sB nS rB nR) x) :
    jcMulPre sB nS rB nR x = x := by
  obtain ⟨h1, h2⟩ := (jcClearCells_iff x).mp hx
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [jcMulPre, testBit_setRegN, Nat.zero_testBit]
  split_ifs with c1 c2
  · have := h2 (q - rB) (by omega); rw [show rB + (q - rB) = q by omega] at this; simp [this]
  · have := h1 (q - sB) (by omega); rw [show sB + (q - sB) = q by omega] at this; simp [this]
  · rfl

/-- **The output agrees with the input off the wires it writes.** -/
theorem jcMulOut_off (z w : Nat) (hw : ¬ JcMulWrites L aB bB sB nS rB nR w) :
    (jcMulOut T G L aB bB xw wE wM nW tSize k sB nS rB nR z).testBit w = z.testBit w := by
  unfold JcMulWrites at hw
  unfold jcMulOut
  simp only [testBit_setRegN]
  split_ifs <;> first | rfl | omega

/-- The output clears its record band. -/
theorem jcMulOut_band (z w : Nat) (h1 : rB ≤ w) (h2 : w < rB + nR) :
    (jcMulOut T G L aB bB xw wE wM nW tSize k sB nS rB nR z).testBit w = false := by
  unfold jcMulOut
  rw [testBit_setRegN, ite_eq_left ⟨h1, h2⟩, Nat.zero_testBit]

/-- **The output commutes with clearing wires it neither reads nor writes.** -/
theorem jcMulOut_clrN (B : List Nat) (z : Nat)
    (hB : ∀ w ∈ B, ¬ JcMulWrites L aB bB sB nS rB nR w ∧ (w < xw ∨ xw + wE ≤ w)) :
    jcMulOut T G L aB bB xw wE wM nW tSize k sB nS rB nR (clrN B z) =
      clrN B (jcMulOut T G L aB bB xw wE wM nW tSize k sB nS rB nR z) := by
  have hr : ∀ E M, (∀ w ∈ B, w < E ∨ E + M ≤ w) → getRegN (clrN B z) E M = getRegN z E M :=
    fun E M h ↦ FormalRV.Audit.Shared.WordContract.getRegN_clrN_off B z E M h
  have haB : ∀ w ∈ B, w < aB ∨ aB + L ≤ w := by
    intro w hw; have := (hB w hw).1; unfold JcMulWrites at this; omega
  have hbB : ∀ w ∈ B, w < bB ∨ bB + L ≤ w := by
    intro w hw; have := (hB w hw).1; unfold JcMulWrites at this; omega
  have hxw : ∀ w ∈ B, w < xw ∨ xw + wE ≤ w := fun w hw ↦ (hB w hw).2
  apply Nat.eq_of_testBit_eq
  intro q
  unfold jcMulOut
  rw [hr aB L haB, hr bB L hbB, hr xw wE hxw]
  simp only [testBit_setRegN, testBit_clrN]
  by_cases hq : q ∈ B
  · have h := (hB q hq).1
    unfold JcMulWrites at h
    simp only [ite_eq_left hq]
    split_ifs <;> first | rfl | omega
  · simp only [ite_eq_right hq]

/-- **The multiplication by window `k` on a recycled-window word**: the registers become
GE2021's `rmPN`/`rmWN` of the window's bits at one piece; the window wires and the records are
kept. -/
theorem jcMul_word {R0 nE : Nat} (hxa : xw + wE ≤ aB) (hab : aB + L ≤ bB) (hbs : bB + L ≤ sB)
    (hsr : sB + nS ≤ rB) (hrR : rB + nR ≤ R0) (regs : Nat × Nat) (h1 : regs.1 < 2 ^ L)
    (h2 : regs.2 < 2 ^ L) (a r : Nat) (ha : a < 2 ^ wE) :
    jcMulOut T G L aB bB xw wE wM nW tSize k sB nS rB nR (qpeWord 0 aB bB L xw wE R0 nE regs a r) =
      qpeWord 0 aB bB L xw wE R0 nE
        (rmPN T 1 G L wE wM regs.1 regs.2 a k nW tSize,
          rmWN T 1 G L wE wM regs.1 regs.2 a k nW tSize) a r := by
  have LY : QPELayout aB bB L xw wE R0 nE :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨g1, g2⟩ := qpeWord_regs (K := 0) LY regs h1 h2 a r
  have g3 := qpeWord_win (K := 0) LY regs a r ha
  unfold jcMulOut
  rw [g1, g2, g3]
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [testBit_setRegN, qpeWord_bit, Nat.zero_testBit]
  split_ifs <;> first | rfl | omega

end Frame

#verify_clean jcClearCells_pre
#verify_clean jcMulOut_off
#verify_clean jcMulOut_band
#verify_clean jcMulOut_clrN
#verify_clean jcMul_word

end FormalRV.Audit.Jacinto2026.Driver
