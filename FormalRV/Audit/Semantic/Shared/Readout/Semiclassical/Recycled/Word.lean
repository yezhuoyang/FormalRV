import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Window
import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract
import FormalRV.QParamSpec.Basis.Readout.QftPhases

/-!
# The words of a recycled-window phase estimation

A recycled-window phase estimation keeps two work registers, `w_exp` window wires that are set,
read and reset window after window, and one record per read exponent bit.  Its basis words are
`qpeWord K p1 p2 PL xw wE R0 nE regs a r`: the registers `regs` on `[p1, p1 + PL)` and
`[p2, p2 + PL)`, the window wires `a` on `[xw, xw + wE)`, the records `r` on `[R0, R0 + nE)`, and
the constant `K` on every other wire.  The four bands only need to be disjoint (`QPELayout`);
their order is the paper's.

Here: the bits of a word (`qpeWord_bit`), the window's Hadamards (`qpeWord_setWin`), the
readout's labels on a word (`qpe_read_fresh`, `qpe_read_guard`, `qpe_read_data`) and its output
label (`qpeWord_readOut`), and reading the registers back (`qpeWord_regs`, `qpeWord_inj`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Audit.Shared.WordContract (setRegN getRegN testBit_setRegN testBit_getRegN setRegN_lt)

/-- The four bands of a recycled-window phase estimation are disjoint. -/
structure QPELayout (p1 p2 PL xw wE R0 nE : Nat) : Prop where
  d12 : p1 + PL ≤ p2 ∨ p2 + PL ≤ p1
  d1x : p1 + PL ≤ xw ∨ xw + wE ≤ p1
  d2x : p2 + PL ≤ xw ∨ xw + wE ≤ p2
  d1R : p1 + PL ≤ R0 ∨ R0 + nE ≤ p1
  d2R : p2 + PL ≤ R0 ∨ R0 + nE ≤ p2
  dxR : xw + wE ≤ R0 ∨ R0 + nE ≤ xw

/-- The word of the registers `regs`, the window wires `a` and the records `r`. -/
def qpeWord (K p1 p2 PL xw wE R0 nE : Nat) (regs : Nat × Nat) (a r : Nat) : Nat :=
  setRegN (setRegN (setRegN (setRegN K p1 PL regs.1) p2 PL regs.2) xw wE a) R0 nE r

section Word

variable {K p1 p2 PL xw wE R0 nE : Nat}

theorem qpeWord_bit (regs : Nat × Nat) (a r q : Nat) :
    (qpeWord K p1 p2 PL xw wE R0 nE regs a r).testBit q =
      if R0 ≤ q ∧ q < R0 + nE then r.testBit (q - R0)
      else if xw ≤ q ∧ q < xw + wE then a.testBit (q - xw)
      else if p2 ≤ q ∧ q < p2 + PL then regs.2.testBit (q - p2)
      else if p1 ≤ q ∧ q < p1 + PL then regs.1.testBit (q - p1) else K.testBit q := by
  unfold qpeWord
  simp only [testBit_setRegN]

theorem qpeWord_lt {dim : Nat} (hK : K < 2 ^ dim) (h1 : p1 + PL ≤ dim) (h2 : p2 + PL ≤ dim)
    (hx : xw + wE ≤ dim) (hR : R0 + nE ≤ dim) (regs : Nat × Nat) (a r : Nat) :
    qpeWord K p1 p2 PL xw wE R0 nE regs a r < 2 ^ dim :=
  setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hK h1) h2) hx) hR

/-- The window's Hadamards set the window wires of a word whose window is clear. -/
theorem qpeWord_setWin (L : QPELayout p1 p2 PL xw wE R0 nE) (regs : Nat × Nat) (r n a : Nat)
    (hn : n ≤ wE) (ha : a < 2 ^ n) :
    setRegN (qpeWord K p1 p2 PL xw wE R0 nE regs 0 r) xw n a =
      qpeWord K p1 p2 PL xw wE R0 nE regs a r := by
  have := L.dxR
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_setRegN, qpeWord_bit, qpeWord_bit]
  by_cases h1 : xw ≤ q ∧ q < xw + n
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left ⟨h1.1, by omega⟩]
  · rw [ite_eq_right h1]
    by_cases hR : R0 ≤ q ∧ q < R0 + nE
    · rw [ite_eq_left hR, ite_eq_left hR]
    · rw [ite_eq_right hR, ite_eq_right hR]
      by_cases h2 : xw ≤ q ∧ q < xw + wE
      · rw [ite_eq_left h2, ite_eq_left h2, Nat.zero_testBit]
        exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha
          (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
      · rw [ite_eq_right h2, ite_eq_right h2]

/-- **The readout's output label on a word**: the window wires cleared and the outcome word
written on the window's records, `r ↦ r + 2^p·b`. -/
theorem qpeWord_readOut (L : QPELayout p1 p2 PL xw wE R0 nE) (regs : Nat × Nat) (n p a r b : Nat)
    (hn : n ≤ wE) (ha : a < 2 ^ n) (hr : r < 2 ^ p) (hb : b < 2 ^ n) (hpn : p + n ≤ nE) :
    windowOut (fun i ↦ xw + i) (fun i ↦ R0 + p + i) n b
        (qpeWord K p1 p2 PL xw wE R0 nE regs a r).testBit =
      (qpeWord K p1 p2 PL xw wE R0 nE regs 0 (r + 2 ^ p * b)).testBit := by
  have := L.dxR
  rw [windowOut_contig xw (R0 + p) b _ n (by omega)]
  have hrb : ∀ j, p ≤ j → r.testBit j = false := fun j hj ↦
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hj))
  have hbb : ∀ j, n ≤ j → b.testBit j = false := fun j hj ↦
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hj))
  have hab : ∀ j, n ≤ j → a.testBit j = false := fun j hj ↦
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hj))
  funext q
  rw [qpeWord_bit, qpeWord_bit, FormalRV.QParamSpec.QftInv.tb_band r b p _ hr]
  by_cases h1 : xw ≤ q ∧ q < xw + n
  · have hR : ¬ (R0 ≤ q ∧ q < R0 + nE) := by omega
    have hx : xw ≤ q ∧ q < xw + wE := ⟨h1.1, by omega⟩
    simp only [ite_eq_left h1, ite_eq_right hR, ite_eq_left hx, Nat.zero_testBit]
  · by_cases h2 : R0 + p ≤ q ∧ q < R0 + p + n
    · have hR : R0 ≤ q ∧ q < R0 + nE := ⟨by omega, by omega⟩
      have hp : ¬ (q - R0 < p) := by omega
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_left hR, ite_eq_right hp]
      congr 1
      omega
    · by_cases h3 : R0 ≤ q ∧ q < R0 + nE
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        by_cases h4 : q - R0 < p
        · simp only [ite_eq_left h4]
        · simp only [ite_eq_right h4]
          rw [hrb _ (by omega), hbb _ (by omega)]
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        by_cases h5 : xw ≤ q ∧ q < xw + wE
        · simp only [ite_eq_left h5, Nat.zero_testBit]
          exact hab _ (by omega)
        · simp only [ite_eq_right h5]

/-- After `i` stages of the readout, the record of stage `i` is still clear. -/
theorem qpe_read_fresh (L : QPELayout p1 p2 PL xw wE R0 nE) (regs : Nat × Nat) (n p a r b i : Nat)
    (hi : i < n) (hn : n ≤ wE) (hr : r < 2 ^ p) (hpn : p + n ≤ nE) :
    windowOut (fun j ↦ xw + j) (fun j ↦ R0 + p + j) i b
      (qpeWord K p1 p2 PL xw wE R0 nE regs a r).testBit (R0 + p + i) = false := by
  have := L.dxR
  rw [windowOut_contig xw (R0 + p) b _ i (by omega)]
  have c1 : ¬ (xw ≤ R0 + p + i ∧ R0 + p + i < xw + i) := by omega
  have c2 : ¬ (R0 + p ≤ R0 + p + i ∧ R0 + p + i < R0 + p + i) := by omega
  have c3 : R0 ≤ R0 + p + i ∧ R0 + p + i < R0 + nE := ⟨by omega, by omega⟩
  simp only [ite_eq_right c1, ite_eq_right c2, qpeWord_bit, ite_eq_left c3, show R0 + p + i - R0 =
    p + i by omega]
  exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num)
    (by omega)))

/-- After `i` stages, a record below stage `i`'s, inside the readout's records, reads the
outcome word `r + 2^p·b`. -/
theorem qpe_read_guard (L : QPELayout p1 p2 PL xw wE R0 nE) (regs : Nat × Nat) (n p a r b i j : Nat)
    (hi : i < n) (hn : n ≤ wE) (hr : r < 2 ^ p) (hpn : p + n ≤ nE) (hj : j < p + i) :
    windowOut (fun j ↦ xw + j) (fun j ↦ R0 + p + j) i b
      (qpeWord K p1 p2 PL xw wE R0 nE regs a r).testBit (R0 + j) = (r + 2 ^ p * b).testBit j := by
  have := L.dxR
  rw [windowOut_contig xw (R0 + p) b _ i (by omega),
    FormalRV.QParamSpec.QftInv.tb_band r b p j hr]
  have c1 : ¬ (xw ≤ R0 + j ∧ R0 + j < xw + i) := by omega
  by_cases hjp : p ≤ j
  · have c2 : R0 + p ≤ R0 + j ∧ R0 + j < R0 + p + i := ⟨by omega, by omega⟩
    have c3 : ¬ (j < p) := by omega
    simp only [ite_eq_right c1, ite_eq_left c2, ite_eq_right c3, show R0 + j - (R0 + p) =
      j - p by omega]
  · have c2 : ¬ (R0 + p ≤ R0 + j ∧ R0 + j < R0 + p + i) := by omega
    have c3 : j < p := by omega
    have c4 : R0 ≤ R0 + j ∧ R0 + j < R0 + nE := ⟨by omega, by omega⟩
    simp only [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3, qpeWord_bit, ite_eq_left c4,
      Nat.add_sub_cancel_left]

/-- After `i` stages, the data bit of stage `i` is still the window's bit `a_i`. -/
theorem qpe_read_data (L : QPELayout p1 p2 PL xw wE R0 nE) (regs : Nat × Nat) (n p a r b i : Nat)
    (hi : i < n) (hn : n ≤ wE) (hpn : p + n ≤ nE) :
    windowOut (fun j ↦ xw + j) (fun j ↦ R0 + p + j) i b
      (qpeWord K p1 p2 PL xw wE R0 nE regs a r).testBit (xw + i) = a.testBit i := by
  have := L.dxR
  rw [windowOut_contig xw (R0 + p) b _ i (by omega)]
  have c1 : ¬ (xw ≤ xw + i ∧ xw + i < xw + i) := by omega
  have c2 : ¬ (R0 + p ≤ xw + i ∧ xw + i < R0 + p + i) := by omega
  have c3 : ¬ (R0 ≤ xw + i ∧ xw + i < R0 + nE) := by omega
  have c4 : xw ≤ xw + i ∧ xw + i < xw + wE := ⟨by omega, by omega⟩
  simp only [ite_eq_right c1, ite_eq_right c2, qpeWord_bit, ite_eq_right c3, ite_eq_left c4,
    Nat.add_sub_cancel_left]

/-- The registers read back from a word. -/
theorem qpeWord_regs (L : QPELayout p1 p2 PL xw wE R0 nE) (regs : Nat × Nat)
    (h1 : regs.1 < 2 ^ PL) (h2 : regs.2 < 2 ^ PL) (a r : Nat) :
    getRegN (qpeWord K p1 p2 PL xw wE R0 nE regs a r) p1 PL = regs.1 ∧
      getRegN (qpeWord K p1 p2 PL xw wE R0 nE regs a r) p2 PL = regs.2 := by
  have := L.d12; have := L.d1x; have := L.d2x; have := L.d1R; have := L.d2R
  refine ⟨Nat.eq_of_testBit_eq (fun i ↦ ?_), Nat.eq_of_testBit_eq (fun i ↦ ?_)⟩
  · rw [testBit_getRegN, qpeWord_bit]
    by_cases hi : i < PL
    · rw [decide_eq_true hi, Bool.true_and, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    · rw [decide_eq_false hi, Bool.false_and]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  · rw [testBit_getRegN, qpeWord_bit]
    by_cases hi : i < PL
    · rw [decide_eq_true hi, Bool.true_and, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    · rw [decide_eq_false hi, Bool.false_and]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- The window wires read back from a word. -/
theorem qpeWord_win (L : QPELayout p1 p2 PL xw wE R0 nE) (regs : Nat × Nat) (a r : Nat)
    (ha : a < 2 ^ wE) : getRegN (qpeWord K p1 p2 PL xw wE R0 nE regs a r) xw wE = a := by
  have := L.dxR
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getRegN, qpeWord_bit]
  by_cases hi : i < wE
  · rw [decide_eq_true hi, Bool.true_and, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
      Nat.add_sub_cancel_left]
  · rw [decide_eq_false hi, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- Words with the same window and records are equal only for equal registers. -/
theorem qpeWord_inj (L : QPELayout p1 p2 PL xw wE R0 nE) {regs regs' : Nat × Nat}
    (h1 : regs.1 < 2 ^ PL) (h2 : regs.2 < 2 ^ PL) (h1' : regs'.1 < 2 ^ PL)
    (h2' : regs'.2 < 2 ^ PL) (a r : Nat)
    (h : qpeWord K p1 p2 PL xw wE R0 nE regs a r = qpeWord K p1 p2 PL xw wE R0 nE regs' a r) :
    regs = regs' := by
  obtain ⟨e1, e2⟩ := qpeWord_regs L regs h1 h2 a r
  obtain ⟨e1', e2'⟩ := qpeWord_regs L regs' h1' h2' a r
  rw [h] at e1 e2
  exact Prod.ext (e1.symm.trans e1') (e2.symm.trans e2')

end Word

#verify_clean qpeWord_setWin
#verify_clean qpeWord_readOut
#verify_clean qpe_read_fresh
#verify_clean qpe_read_guard
#verify_clean qpe_read_data
#verify_clean qpeWord_regs
#verify_clean qpeWord_win
#verify_clean qpeWord_inj

end FormalRV.Audit.Shared.Semiclassical
