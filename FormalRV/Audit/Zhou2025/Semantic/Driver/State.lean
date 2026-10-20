import FormalRV.Audit.Zhou2025.Semantic.Driver.Lower
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Kernel

/-!
# The recycled-window driver's state, branch by branch

After `m` windows the driver has read `p_m = min(nE, m·wE)` exponent bits into records.  With the
multiplications' records forgotten, its state is a sum over the readout's record words `r`
(`zhPhi`): each branch is a superposition over the prepared coset indices and the exponent
`e < 2^p_m` of the word `zhWord` that holds

* the work registers of the runway arithmetic after `m` windows of `e` (`zhRegs`, GE2021's
  `physT`): the multiplications are controlled by the window wires, so the registers are those of
  the full exponent `e`;
* clear window wires (each read bit was reset), the control `1`, and the records `r`;

with the amplitude `zhAmp`: the preparations' `hadS(P·cm)²` and, per read bit `p`, the window's
Hadamard and the semiclassical stage, `zhBit p e_p r = (√2/2) · stageAmp (p mod nA) e_p y`, `y` the
record word of `p`'s register.

This module holds the words and their algebra: admission by the multiplication's row
(`zhWord_pre`), the window's Hadamards (`zhWord_setWin`), the multiplication's output
(`zhWord_mult`), and the readout's output label (`zhWord_readOut`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Zhou2025.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open GEWordContract (setRegN getRegN testBit_setRegN setRegN_lt getRegN_lt)
open FormalRV.Audit.Shared.Semiclassical (stageAmp rotPhase rotPhase_eq stage_phase stageFactor rotW
  windowFactor)
open GERunway (rtwN rtw_bit physT rsStateN rsStepN rmPN rmWN rmQN mrClrN mrPreN rm_bounds
  cosetEnc cosetEnc_lt)

/-! ## The words -/

section Words

variable (pb wb xw wE ctrl PL R0 nE : Nat)

/-- The driver's word: the two work registers, the window wires `a`, the control and the readout
records `r`; every other wire clear. -/
def zhWord (regs : Nat × Nat) (a r : Nat) : Nat :=
  setRegN (rtwN pb wb xw wE ctrl PL (a, regs.1, regs.2)) R0 nE r

variable {pb wb xw wE ctrl PL R0 nE}

theorem zhWord_bit (regs : Nat × Nat) (a r q : Nat) :
    (zhWord pb wb xw wE ctrl PL R0 nE regs a r).testBit q =
      if R0 ≤ q ∧ q < R0 + nE then r.testBit (q - R0)
      else if ctrl ≤ q ∧ q < ctrl + 1 then true
      else if xw ≤ q ∧ q < xw + wE then a.testBit (q - xw)
      else if wb ≤ q ∧ q < wb + PL then regs.2.testBit (q - wb)
      else if pb ≤ q ∧ q < pb + PL then regs.1.testBit (q - pb) else false := by
  unfold zhWord
  rw [testBit_setRegN, rtw_bit]

theorem zhWord_lt {dim : Nat} (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw) (hxc : xw + wE ≤ ctrl)
    (hcR : ctrl < R0) (hfit : R0 + nE ≤ dim) (regs : Nat × Nat) (a r : Nat) :
    zhWord pb wb xw wE ctrl PL R0 nE regs a r < 2 ^ dim :=
  setRegN_lt (GERunway.rtw_lt (dim := dim) hpw hwx hxc (by omega) _) hfit

/-- ★ The window's Hadamards set the window wires of a word whose window is clear. -/
theorem zhWord_setWin (hxc : xw + wE ≤ ctrl) (hcR : ctrl < R0) (regs : Nat × Nat) (r n a : Nat) (hn : n ≤ wE) (ha : a < 2 ^ n) :
    setRegN (zhWord pb wb xw wE ctrl PL R0 nE regs 0 r) xw n a =
      zhWord pb wb xw wE ctrl PL R0 nE regs a r := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_setRegN, zhWord_bit, zhWord_bit]
  by_cases h1 : xw ≤ q ∧ q < xw + n
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_pos ⟨h1.1, by omega⟩]
  · rw [if_neg h1]
    by_cases h2 : xw ≤ q ∧ q < xw + wE
    · rw [if_neg (by omega), if_neg (by omega), if_pos h2, if_neg (by omega), if_neg (by omega),
        if_pos h2, Nat.zero_testBit]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
    · split_ifs <;> rfl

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
  have g1 : getRegN (zhWord pb wb xw wE ctrl (P * L) R0 nE regs a r) pb (P * L) = regs.1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [GEWordContract.testBit_getRegN, zhWord_bit]
    by_cases hi : i < P * L
    · rw [decide_eq_true hi, Bool.true_and, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    · rw [decide_eq_false hi, Bool.false_and]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  have g2 : getRegN (zhWord pb wb xw wE ctrl (P * L) R0 nE regs a r) wb (P * L) = regs.2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [GEWordContract.testBit_getRegN, zhWord_bit]
    by_cases hi : i < P * L
    · rw [decide_eq_true hi, Bool.true_and, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    · rw [decide_eq_false hi, Bool.false_and]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  have g3 : getRegN (zhWord pb wb xw wE ctrl (P * L) R0 nE regs a r) xw wE = a := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [GEWordContract.testBit_getRegN, zhWord_bit]
    by_cases hi : i < wE
    · rw [decide_eq_true hi, Bool.true_and, if_neg (by omega), if_neg (by omega),
        if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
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

/-- ★ **The readout's label on a driver word**: the window wires cleared and the outcome word
written on the window's records, `r ↦ r + 2^p·b`. -/
theorem zhWord_readOut (regs : Nat × Nat) (n p a r b : Nat) (hn : n ≤ wE) (ha : a < 2 ^ n)
    (hr : r < 2 ^ p) (hb : b < 2 ^ n) (hpn : p + n ≤ nE) (hxc : xw + wE ≤ ctrl)
    (hcR : ctrl < R0) :
    FormalRV.Audit.Shared.Semiclassical.windowOut (fun i ↦ xw + i) (fun i ↦ R0 + p + i) n b
        (zhWord pb wb xw wE ctrl PL R0 nE regs a r).testBit =
      (zhWord pb wb xw wE ctrl PL R0 nE regs 0 (r + 2 ^ p * b)).testBit := by
  rw [FormalRV.Audit.Shared.Semiclassical.windowOut_contig xw (R0 + p) b _ n (Or.inl (by omega))]
  have hrb : ∀ j, p ≤ j → r.testBit j = false := fun j hj ↦
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hj))
  have hbb : ∀ j, n ≤ j → b.testBit j = false := fun j hj ↦
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hj))
  have hab : ∀ j, n ≤ j → a.testBit j = false := fun j hj ↦
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hj))
  funext q
  rw [zhWord_bit, zhWord_bit, FormalRV.QParamSpec.CorpusShor.QftInv.tb_band r b p _ hr]
  by_cases h1 : xw ≤ q ∧ q < xw + n
  · have hR : ¬ (R0 ≤ q ∧ q < R0 + nE) := by omega
    have hc : ¬ (ctrl ≤ q ∧ q < ctrl + 1) := by omega
    have hx : xw ≤ q ∧ q < xw + wE := ⟨h1.1, by omega⟩
    simp only [if_pos h1, if_neg hR, if_neg hc, if_pos hx, Nat.zero_testBit]
  · by_cases h2 : R0 + p ≤ q ∧ q < R0 + p + n
    · have hR : R0 ≤ q ∧ q < R0 + nE := ⟨by omega, by omega⟩
      have hp : ¬ (q - R0 < p) := by omega
      simp only [if_neg h1, if_pos h2, if_pos hR, if_neg hp]
      congr 1
      omega
    · by_cases h3 : R0 ≤ q ∧ q < R0 + nE
      · simp only [if_neg h1, if_neg h2, if_pos h3]
        by_cases h4 : q - R0 < p
        · simp only [if_pos h4]
        · simp only [if_neg h4]
          rw [hrb _ (by omega), hbb _ (by omega)]
      · simp only [if_neg h1, if_neg h2, if_neg h3]
        by_cases h5 : xw ≤ q ∧ q < xw + wE
        · have hc : ¬ (ctrl ≤ q ∧ q < ctrl + 1) := by omega
          simp only [if_neg hc, if_pos h5, Nat.zero_testBit]
          exact hab _ (by omega)
        · simp only [if_neg h5]

end Words

/-! ## The registers, window by window -/

section Regs

variable (T : Nat → Nat) (P G L cm N wE wM nW tSize : Nat)

/-- The work registers after `m` windows, from the prepared cosets `x.1` and exponent `x.2`:
GE2021's `physT`. -/
def zhRegs (m : Nat) (x : (Nat × Nat) × Nat) : Nat × Nat :=
  ((physT T P G L cm N wE wM nW tSize m x).2.1, (physT T P G L cm N wE wM nW tSize m x).2.2)

/-- The first `m` windows read the exponent's first `m·wE` bits only. -/
theorem rsStateN_low (x y : Nat) :
    ∀ (m e e' : Nat), (∀ j < m * wE, e.testBit j = e'.testBit j) →
      rsStateN T P G L wE wM x y e nW tSize m = rsStateN T P G L wE wM x y e' nW tSize m
  | 0, _, _, _ => rfl
  | m + 1, e, e', h => by
      simp only [rsStateN]
      rw [rsStateN_low x y m e e' (fun j hj ↦ h j (by nlinarith))]
      have hw : (e >>> (m * wE)) % 2 ^ wE = (e' >>> (m * wE)) % 2 ^ wE := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
          Nat.testBit_shiftRight]
        by_cases hi : i < wE
        · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
          exact h _ (by rw [Nat.succ_mul]; omega)
        · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
      simp only [rsStepN, hw]

/-- The register pair stays inside its two registers. -/
theorem rsStateN_lt (x y e : Nat) (hx : x < 2 ^ (P * L)) (hy : y < 2 ^ (P * L)) :
    ∀ m, rsStateN T P G L wE wM x y e nW tSize m < 2 ^ (P * L) * 2 ^ (P * L)
  | 0 => by
      show x + 2 ^ (P * L) * y < _
      nlinarith [Nat.two_pow_pos (P * L)]
  | m + 1 => by
      show rsStepN T P G L wE wM _ e m nW tSize < _
      unfold rsStepN
      obtain ⟨b1, b2⟩ := rm_bounds T P G L wE wM
        (rsStateN T P G L wE wM x y e nW tSize m % 2 ^ (P * L))
        (rsStateN T P G L wE wM x y e nW tSize m / 2 ^ (P * L))
        ((e >>> (m * wE)) % 2 ^ wE) m nW tSize
      nlinarith [Nat.two_pow_pos (P * L)]

theorem zhRegs_lt (hL : L = G + cm) (m : Nat) (x : (Nat × Nat) × Nat) :
    (zhRegs T P G L cm N wE wM nW tSize m x).1 < 2 ^ (P * L) ∧
      (zhRegs T P G L cm N wE wM nW tSize m x).2 < 2 ^ (P * L) := by
  have h1 := cosetEnc_lt G cm P N 1 x.1.1
  have h2 := cosetEnc_lt G cm P N 0 x.1.2
  rw [← hL] at h1 h2
  have hS := rsStateN_lt T P G L wE wM nW tSize _ _ x.2 h1 h2 m
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
  show _ / 2 ^ (P * L) < _
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  rw [mul_comm] at hS
  exact hS

/-- ★ **One more window**: on the exponent extended by the window's bits `a`, the registers after
window `m` are GE2021's multiplication `rmPN`/`rmWN` of the registers before it. -/
theorem zhRegs_succ (m : Nat) (x : (Nat × Nat) × Nat) (a : Nat) (hx : x.2 < 2 ^ (m * wE))
    (ha : a < 2 ^ wE) :
    zhRegs T P G L cm N wE wM nW tSize (m + 1) (x.1, x.2 + 2 ^ (m * wE) * a) =
      (rmPN T P G L wE wM (zhRegs T P G L cm N wE wM nW tSize m x).1
          (zhRegs T P G L cm N wE wM nW tSize m x).2 a m nW tSize,
        rmWN T P G L wE wM (zhRegs T P G L cm N wE wM nW tSize m x).1
          (zhRegs T P G L cm N wE wM nW tSize m x).2 a m nW tSize) := by
  have hlow := rsStateN_low T P G L wE wM nW tSize (cosetEnc G cm P N 1 x.1.1)
    (cosetEnc G cm P N 0 x.1.2) m (x.2 + 2 ^ (m * wE) * a) x.2 (fun j hj ↦ by
      rw [FormalRV.QParamSpec.CorpusShor.QftInv.tb_band x.2 a (m * wE) j hx, if_pos hj])
  have hwin : ((x.2 + 2 ^ (m * wE) * a) >>> (m * wE)) % 2 ^ wE = a := by
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hx, zero_add, Nat.mod_eq_of_lt ha]
  obtain ⟨b1, b2⟩ := rm_bounds T P G L wE wM (zhRegs T P G L cm N wE wM nW tSize m x).1
    (zhRegs T P G L cm N wE wM nW tSize m x).2 a m nW tSize
  simp only [zhRegs, physT] at b1 b2 ⊢
  simp only [rsStateN, rsStepN, hlow, hwin]
  refine Prod.ext ?_ ?_
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b1]
  · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt b1, zero_add]

end Regs

/-! ## The amplitudes -/

/-- The record word of bit `p`'s register: the low register's records, or the high register's
(the records from `nA` on). -/
def regWord (nA p r : Nat) : Nat := if p < nA then r else r / 2 ^ nA

/-- What bit `p` contributes for the data bit `b` and the records `r`: the window's Hadamard and
the semiclassical stage of `p`'s register. -/
noncomputable def zhBit (nA p : Nat) (b : Bool) (r : Nat) : ℂ :=
  (Real.sqrt 2 / 2 : ℂ) * stageAmp (p % nA) b (regWord nA p r)

/-- The amplitude after `pm` read bits: the preparations' and the read bits'. -/
noncomputable def zhAmp (Pcm nA pm r : Nat) (x : (Nat × Nat) × Nat) : ℂ :=
  GEFullStatePilot.hadS Pcm * GEFullStatePilot.hadS Pcm *
    ∏ p ∈ Finset.range pm, zhBit nA p (x.2.testBit p) r

/-- The rotations' phase of a stage, its guards read from the records just below it, is the
semiclassical kernel's. -/
theorem rotW_eq_rotPhase (j y : Nat) (guard : Nat → Bool)
    (hg : ∀ t < j, guard t = y.testBit (j - 1 - t)) :
    rotW j zAngle guard = rotPhase j y := by
  unfold rotW rotPhase
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl (fun t ht ↦ ?_)
  have ht' := Finset.mem_range.mp ht
  rw [hg (j - 1 - t) (by omega), show j - 1 - (j - 1 - t) = t by omega]
  have e : 1 + (j - 1 - t) = j - t := by omega
  simp only [zAngle, e]

/-- `zhBit` reads the records at and below its bit only. -/
theorem zhBit_low (nA p : Nat) (b : Bool) (r r' : Nat) (hp : p < 2 * nA)
    (h : ∀ j ≤ p, r.testBit j = r'.testBit j) : zhBit nA p b r = zhBit nA p b r' := by
  have hw : regWord nA p r % 2 ^ (p % nA + 1) = regWord nA p r' % 2 ^ (p % nA + 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < p % nA + 1
    · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
      unfold regWord
      by_cases hpn : p < nA
      · rw [if_pos hpn, if_pos hpn]
        rw [Nat.mod_eq_of_lt hpn] at hi
        exact h i (by omega)
      · rw [if_neg hpn, if_neg hpn, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        have hm : p % nA = p - nA := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm] at hi
        exact h _ (by omega)
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
  unfold zhBit stageAmp
  rw [hw]

/-- ★ **A readout stage's factor, with the window's Hadamard, is `zhBit`**: stage `p` of a window
rotates by the records `p − 1 − t`, `t < p mod nA`, and writes record `p`. -/
theorem stage_zhBit (nA p : Nat) (a : Bool) (r' : Nat) (hnA : 0 < nA) (hp : p < 2 * nA) :
    (Real.sqrt 2 / 2 : ℂ) * stageFactor (p % nA) zAngle (fun t ↦ r'.testBit (p - 1 - t))
        (r'.testBit p) a = zhBit nA p a r' := by
  have hy : ∀ t < p % nA, r'.testBit (p - 1 - t) =
      (regWord nA p r').testBit (p % nA - 1 - t) := by
    intro t ht
    unfold regWord
    by_cases hpn : p < nA
    · rw [if_pos hpn, Nat.mod_eq_of_lt hpn]
    · rw [if_neg hpn, Nat.testBit_div_two_pow]
      have hm : p % nA = p - nA := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm] at ht ⊢
      congr 1
      omega
  have hb : r'.testBit p = (regWord nA p r').testBit (p % nA) := by
    unfold regWord
    by_cases hpn : p < nA
    · rw [if_pos hpn, Nat.mod_eq_of_lt hpn]
    · rw [if_neg hpn, Nat.testBit_div_two_pow]
      have hm : p % nA = p - nA := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      congr 1
      omega
  unfold zhBit stageAmp stageFactor
  rw [rotW_eq_rotPhase (p % nA) (regWord nA p r') _ hy, hb, ← stage_phase]

#verify_clean zhWord_setWin
#verify_clean zhWord_pre
#verify_clean zhWord_mult
#verify_clean zhWord_readOut
#verify_clean zhRegs_lt
#verify_clean zhRegs_succ
#verify_clean zhBit_low
#verify_clean stage_zhBit

end FormalRV.Audit.Zhou2025.Driver
