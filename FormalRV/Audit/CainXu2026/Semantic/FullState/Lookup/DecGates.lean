import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.DecLevel

/-!
# Decoded lookup: the unitary stages as gate trees, on the lookup's states

This module gives the unitary stages of Cain–Xu's decoded lookup as gate trees and says what each
does to the lookup's states (`dqSt`). It defines the copy tree (`cpFirst`, `cpDbl`, `cpRound`,
`cpGate`, and `cpInvGate` for `decQROMCopiesInv`) and the un-level CNOTs `ulGate`, proves their
effect on any bits (`cpRound_at`, `cpRound_off`, `lvGate_hi`, `ulGate_lo`, ...) and on the states:
`cpGate_state` (every copy of every address bit from a clear copy band), `cpInvGate_state` (the band
clear again), `lv_state` and `lvAll_state` (the levels move the flag to the address under the
control) and `ul_state`. It ends with well-typedness and window facts (`cpGate_wt`, `cpGate_gin`,
...). `DecWrite` builds on it.
-/

set_option autoImplicit false

/-! ## The decoded lookup's gates, on its states

The unitary stages of `decodedQROMSegCoh` as gate trees, and what each does to the states of
`DecWords`: the control's CNOT sets and clears flag `0`; the copy tree writes and clears the
copies of the address bits, one doubling round at a time; level `j` moves the flag `2^j` places
up when address bit `j` is set; un-level `j`'s CNOTs put the flag back down and leave its copy
above for the measured cells. Each tree is also well typed and touches no record wire. -/

namespace FormalRV.Audit.CainXu2026.CxDQ

open FormalRV.Core
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParamSpec.BasisAscFrame
open FormalRV.QParamSpec.CallFrame (gIn gIn_ascGate gIn_cxLevel gIn_ccxLevel)
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

/-! ### The copy tree, on any bits -/

/-- the first copy of each address bit -/
def cpFirst (d ab cB : Nat) : Gate := ascGate (fun j ↦ Gate.CX (ab + j) (cB + 2 ^ j - 1)) d

/-- doubling round `r` on the copies of address bit `m`: the first `2^r` copied once more -/
def cpDbl (cB r m : Nat) : Gate :=
  ascGate (fun i ↦ Gate.CX (cB + 2 ^ m - 1 + i) (cB + 2 ^ m - 1 + 2 ^ r + i)) (2 ^ r)

/-- doubling round `r`: every address bit above `r` -/
def cpRound (d cB r : Nat) : Gate := ascGate (fun j ↦ cpDbl cB r (r + 1 + j)) (d - 1 - r)

/-- `decQROMCopies` -/
def cpGate (d ab cB : Nat) : Gate := .seq (cpFirst d ab cB) (ascGate (cpRound d cB) (d - 1))

/-- `decQROMCopiesInv`: the rounds from the last down, then the first copies -/
def cpInvGate (d ab cB : Nat) : Gate :=
  .seq (ascGate (fun t ↦ cpRound d cB (d - 2 - t)) (d - 1)) (cpFirst d ab cB)

theorem cpFirst_off (d ab cB : Nat) (f : BasisFn) {q : Nat}
    (hq : ∀ j, j < d → q ≠ cB + 2 ^ j - 1) : Gate.applyNat (cpFirst d ab cB) f q = f q :=
  cxAsc_off (fun j ↦ ab + j) (fun j ↦ cB + 2 ^ j - 1) q d hq f

theorem cpFirst_at (d ab cB : Nat) (f : BasisFn)
    (hsep : ∀ i, i < d → ∀ j, j < d → ab + i ≠ cB + 2 ^ j - 1) {j : Nat} (hj : j < d) :
    Gate.applyNat (cpFirst d ab cB) f (cB + 2 ^ j - 1) =
      xor (f (cB + 2 ^ j - 1)) (f (ab + j)) :=
  cxAsc_at (fun j ↦ ab + j) (fun j ↦ cB + 2 ^ j - 1) d hsep
    (fun a _ b _ hab he ↦ by
      have := slot_inj (cB := cB) (m := a) (m' := b) (i := 0) (i' := 0) (Nat.two_pow_pos a)
        (Nat.two_pow_pos b) (by
          show cB + 2 ^ a - 1 + 0 = cB + 2 ^ b - 1 + 0
          rw [Nat.add_zero, Nat.add_zero]; exact he)
      omega) j hj f

theorem cpDbl_off (cB r m : Nat) (f : BasisFn) {q : Nat}
    (hq : ∀ i, i < 2 ^ r → q ≠ cB + 2 ^ m - 1 + 2 ^ r + i) :
    Gate.applyNat (cpDbl cB r m) f q = f q :=
  cxAsc_off (fun i ↦ cB + 2 ^ m - 1 + i) (fun i ↦ cB + 2 ^ m - 1 + 2 ^ r + i) q (2 ^ r) hq f

theorem cpDbl_at (cB r m : Nat) (f : BasisFn) {i : Nat} (hi : i < 2 ^ r) :
    Gate.applyNat (cpDbl cB r m) f (cB + 2 ^ m - 1 + 2 ^ r + i) =
      xor (f (cB + 2 ^ m - 1 + 2 ^ r + i)) (f (cB + 2 ^ m - 1 + i)) :=
  cxAsc_at (fun i ↦ cB + 2 ^ m - 1 + i) (fun i ↦ cB + 2 ^ m - 1 + 2 ^ r + i) (2 ^ r)
    (fun a ha b hb ↦ by
      show cB + 2 ^ m - 1 + a ≠ cB + 2 ^ m - 1 + 2 ^ r + b
      omega)
    (fun a ha b hb hab ↦ by
      show cB + 2 ^ m - 1 + 2 ^ r + a ≠ cB + 2 ^ m - 1 + 2 ^ r + b
      omega) i hi f

/-- a round leaves alone every wire that is not one of its targets -/
theorem cpRound_off (d cB r : Nat) (f : BasisFn) {q : Nat}
    (hq : ∀ m, r < m → m < d → ∀ i, i < 2 ^ r → q ≠ cB + 2 ^ m - 1 + 2 ^ r + i) :
    Gate.applyNat (cpRound d cB r) f q = f q :=
  ascGate_off (fun j ↦ cpDbl cB r (r + 1 + j)) q (d - 1 - r)
    (fun j hj g ↦ cpDbl_off cB r (r + 1 + j) g
      (fun i hi ↦ hq (r + 1 + j) (by omega) (by omega) i hi)) f

/-- a target of round `r` gets the XOR of the copy `2^r` slots below it -/
theorem cpRound_at (d cB r : Nat) (f : BasisFn) {m i : Nat} (hrm : r < m) (hm : m < d)
    (hi : i < 2 ^ r) :
    Gate.applyNat (cpRound d cB r) f (cB + 2 ^ m - 1 + 2 ^ r + i) =
      xor (f (cB + 2 ^ m - 1 + 2 ^ r + i)) (f (cB + 2 ^ m - 1 + i)) := by
  obtain ⟨j0, rfl⟩ : ∃ j0, m = r + 1 + j0 := ⟨m - r - 1, by omega⟩
  have hlow := dbl_lt (show r < r + 1 + j0 by omega) (Nat.two_pow_pos r)
  have hne : ∀ k, k ≠ j0 → ∀ s, s < 2 ^ (r + 1 + j0) → ∀ i', i' < 2 ^ r →
      cB + 2 ^ (r + 1 + j0) - 1 + s ≠ cB + 2 ^ (r + 1 + k) - 1 + 2 ^ r + i' := by
    intro k hkj s hs i' hi' he
    have := slot_inj (cB := cB) hs (dbl_lt (show r < r + 1 + k by omega) hi') (by omega)
    omega
  have hread : ∀ g g' : BasisFn,
      (∀ q, (q = cB + 2 ^ (r + 1 + j0) - 1 + 2 ^ r + i ∨ q = cB + 2 ^ (r + 1 + j0) - 1 + i) →
        g q = g' q) →
      Gate.applyNat (cpDbl cB r (r + 1 + j0)) g (cB + 2 ^ (r + 1 + j0) - 1 + 2 ^ r + i) =
        Gate.applyNat (cpDbl cB r (r + 1 + j0)) g' (cB + 2 ^ (r + 1 + j0) - 1 + 2 ^ r + i) := by
    intro g g' h
    rw [cpDbl_at cB r _ g hi, cpDbl_at cB r _ g' hi, h _ (Or.inl rfl), h _ (Or.inr rfl)]
  have key := ascGate_at (fun j ↦ cpDbl cB r (r + 1 + j))
    (cB + 2 ^ (r + 1 + j0) - 1 + 2 ^ r + i) j0
    (fun q ↦ q = cB + 2 ^ (r + 1 + j0) - 1 + 2 ^ r + i ∨ q = cB + 2 ^ (r + 1 + j0) - 1 + i)
    hread (d - 1 - r) (by omega)
    (fun k _ hkj g ↦ cpDbl_off cB r (r + 1 + k) g (fun i' hi' he ↦
      hne k hkj (2 ^ r + i) (dbl_lt (by omega) hi) i' hi' (by omega)))
    (fun k hk q hq g ↦ cpDbl_off cB r (r + 1 + k) g (fun i' hi' he ↦ by
      rcases hq with rfl | rfl
      · exact hne k (by omega) (2 ^ r + i) (dbl_lt (by omega) hi) i' hi' (by omega)
      · exact hne k (by omega) i (by omega) i' hi' he)) f
  exact key.trans (cpDbl_at cB r _ f hi)

/-- a target of round `r`, by its slot -/
theorem cpRound_tgt (d cB r : Nat) (f : BasisFn) {m s : Nat} (hrm : r < m) (hm : m < d)
    (h1 : 2 ^ r ≤ s) (h2 : s < 2 ^ (r + 1)) :
    Gate.applyNat (cpRound d cB r) f (cB + 2 ^ m - 1 + s) =
      xor (f (cB + 2 ^ m - 1 + s)) (f (cB + 2 ^ m - 1 + (s - 2 ^ r))) := by
  have hp := Nat.pow_succ 2 r
  have h := cpRound_at d cB r f hrm hm (i := s - 2 ^ r) (by omega)
  rw [show cB + 2 ^ m - 1 + 2 ^ r + (s - 2 ^ r) = cB + 2 ^ m - 1 + s by omega] at h
  exact h

/-- a copy wire that is no target of round `r` -/
theorem cpRound_keep (d cB r : Nat) (f : BasisFn) {m s : Nat} (hs : s < 2 ^ m)
    (h : ¬ (r < m ∧ 2 ^ r ≤ s ∧ s < 2 ^ (r + 1))) :
    Gate.applyNat (cpRound d cB r) f (cB + 2 ^ m - 1 + s) = f (cB + 2 ^ m - 1 + s) :=
  cpRound_off d cB r f (fun m' hrm' _ i hi he ↦ by
    have hp := Nat.pow_succ 2 r
    have := slot_inj (cB := cB) hs (dbl_lt hrm' hi) (by omega)
    omega)

/-! ### Level and un-level, on any bits -/

theorem lvGate_off (j fB cB : Nat) (f : BasisFn) {q : Nat}
    (hq : q < fB ∨ fB + 2 ^ (j + 1) ≤ q) : Gate.applyNat (lvGate j fB cB) f q = f q := by
  have hp := Nat.pow_succ 2 j
  show Gate.applyNat (cxLevel (fB + 2 ^ j) 1 fB 1 (2 ^ j))
    (Gate.applyNat (ccxLevel fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 (2 ^ j)) f) q = f q
  rw [cxLevel_off _ _ _ _ _ q (2 ^ j) (fun k hk ↦ by omega),
    ccxLevel_off _ _ _ _ _ _ _ q (2 ^ j) (fun k hk ↦ by omega)]

theorem lvGate_hi (j fB cB : Nat) (f : BasisFn)
    (hsep : fB + 2 ^ (j + 1) ≤ cB + 2 ^ j - 1 ∨ cB + 2 ^ (j + 1) - 1 ≤ fB) {k : Nat}
    (hk : k < 2 ^ j) :
    Gate.applyNat (lvGate j fB cB) f (fB + 2 ^ j + k) =
      xor (f (fB + 2 ^ j + k)) (f (fB + k) && f (cB + 2 ^ j - 1 + k)) := by
  have hp := Nat.pow_succ 2 j
  have h1 := cxLevel_off (fB + 2 ^ j) 1 fB 1
    (Gate.applyNat (ccxLevel fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 (2 ^ j)) f)
    (fB + 2 ^ j + k) (2 ^ j) (fun k' hk' ↦ by omega)
  have h2 := ccxLevel_at fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 (by decide) f (2 ^ j)
    (fun a ha b hb ↦ by omega) (fun a ha b hb ↦ by omega) k hk
  simp only [Nat.one_mul] at h2
  show Gate.applyNat (cxLevel (fB + 2 ^ j) 1 fB 1 (2 ^ j))
    (Gate.applyNat (ccxLevel fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 (2 ^ j)) f)
      (fB + 2 ^ j + k) = _
  rw [h1, h2]

theorem lvGate_lo (j fB cB : Nat) (f : BasisFn)
    (hsep : fB + 2 ^ (j + 1) ≤ cB + 2 ^ j - 1 ∨ cB + 2 ^ (j + 1) - 1 ≤ fB) {k : Nat}
    (hk : k < 2 ^ j) :
    Gate.applyNat (lvGate j fB cB) f (fB + k) =
      xor (f (fB + k)) (xor (f (fB + 2 ^ j + k)) (f (fB + k) && f (cB + 2 ^ j - 1 + k))) := by
  have hp := Nat.pow_succ 2 j
  have h0 := cxLevel_at (fB + 2 ^ j) 1 fB 1 (by decide)
    (Gate.applyNat (ccxLevel fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 (2 ^ j)) f) (2 ^ j)
    (fun a ha b hb ↦ by omega) k hk
  have h1 := ccxLevel_off fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 f (fB + k) (2 ^ j)
    (fun k' hk' ↦ by omega)
  have h2 := ccxLevel_at fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 (by decide) f (2 ^ j)
    (fun a ha b hb ↦ by omega) (fun a ha b hb ↦ by omega) k hk
  simp only [Nat.one_mul] at h0 h2
  show Gate.applyNat (cxLevel (fB + 2 ^ j) 1 fB 1 (2 ^ j))
    (Gate.applyNat (ccxLevel fB 1 (cB + 2 ^ j - 1) 1 (fB + 2 ^ j) 1 (2 ^ j)) f) (fB + k) = _
  rw [h0, h1, h2]

/-- un-level `j`'s CNOTs: each upper flag XORed back into the flag `2^j` places below -/
def ulGate (j fB : Nat) : Gate := cxLevel (fB + 2 ^ j) 1 fB 1 (2 ^ j)

theorem ulGate_lo (j fB : Nat) (f : BasisFn) {k : Nat} (hk : k < 2 ^ j) :
    Gate.applyNat (ulGate j fB) f (fB + k) = xor (f (fB + k)) (f (fB + 2 ^ j + k)) := by
  have h := cxLevel_at (fB + 2 ^ j) 1 fB 1 (by decide) f (2 ^ j) (fun a ha b hb ↦ by omega)
    k hk
  simp only [Nat.one_mul] at h
  exact h

theorem ulGate_off (j fB : Nat) (f : BasisFn) {q : Nat} (hq : q < fB ∨ fB + 2 ^ j ≤ q) :
    Gate.applyNat (ulGate j fB) f q = f q :=
  cxLevel_off _ _ _ _ f q (2 ^ j) (fun k hk ↦ by omega)

/-! ### On the states -/

section States

variable {dim W pb ps sl ss d ab fB ctl cb : Nat}

/-- a copy wire lies in the copy band -/
theorem slot_band {fB d m s : Nat} (hm : m < d) (hs : s < 2 ^ m) :
    fB + 2 ^ d ≤ fB + 2 ^ d + 2 ^ m - 1 + s ∧
      fB + 2 ^ d + 2 ^ m - 1 + s < fB + 2 ^ (d + 1) - 1 := by
  have := blk_lt hm hs
  have := Nat.pow_succ 2 d
  have := Nat.two_pow_pos m
  have := Nat.two_pow_pos d
  omega

/-- the control's CNOT on a state with no flag sets flag `0` to the control -/
theorem cxOn_state (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (cv pv z : Nat) :
    Gate.applyNat (Gate.CX ctl fB) (Nat.testBit (dqSt W pb ps sl ss fB cb d 0 cv pv z)) =
      Nat.testBit (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) cv pv z) := by
  have hpd := Nat.two_pow_pos d
  have hps := Nat.pow_succ 2 d
  have hctl := dqSt_ctl G 0 cv pv z
  have hf0 := dqSt_flag G 0 cv pv z (i := 0) hpd
  rw [Nat.add_zero] at hf0
  refine dqSt_gate G _ _ _ _ _ _ _ (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · have htgt : (fvJ d ab ctl 0 z).testBit i = (z.testBit ctl && decide (getRegN z ab 0 = i)) :=
      testBit_fwN d _ hi
    show update _ fB _ (fB + i) = _
    rw [htgt, getRegN_zero]
    by_cases h0 : i = 0
    · subst h0
      rw [Nat.add_zero, update_eq, hf0, hctl, Nat.zero_testBit]
      simp
    · rw [update_neq _ _ _ _ (by omega), dqSt_flag G _ _ _ _ hi, Nat.zero_testBit,
        decide_eq_false (by omega : ¬ 0 = i)]
      simp
  · show update _ fB _ (fB + 2 ^ d + p) = _
    rw [update_neq _ _ _ _ (by omega), dqSt_copy G _ _ _ _ hp]
  · show update _ fB _ q = _
    rw [update_neq _ _ _ _ (by omega)]

/-- the control's CNOT on a state whose only flag is flag `0` clears it -/
theorem cxOff_state (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (cv pv z : Nat) :
    Gate.applyNat (Gate.CX ctl fB)
        (Nat.testBit (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) cv pv z)) =
      Nat.testBit (dqSt W pb ps sl ss fB cb d 0 cv pv z) := by
  have hpd := Nat.two_pow_pos d
  have hps := Nat.pow_succ 2 d
  have hctl := dqSt_ctl G (fvJ d ab ctl 0 z) cv pv z
  have hfl : ∀ i, i < 2 ^ d →
      (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) cv pv z).testBit (fB + i) =
        (z.testBit ctl && decide (0 = i)) := by
    intro i hi
    have h : (fvJ d ab ctl 0 z).testBit i = (z.testBit ctl && decide (getRegN z ab 0 = i)) :=
      testBit_fwN d _ hi
    rw [getRegN_zero] at h
    rw [dqSt_flag G _ _ _ _ hi, h]
  have hf0 := hfl 0 hpd
  rw [Nat.add_zero] at hf0
  refine dqSt_gate G _ _ _ _ _ _ _ (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · show update _ fB _ (fB + i) = _
    rw [Nat.zero_testBit]
    by_cases h0 : i = 0
    · subst h0
      rw [Nat.add_zero, update_eq, hf0, hctl]
      simp
    · rw [update_neq _ _ _ _ (by omega), hfl i hi, decide_eq_false (by omega : ¬ 0 = i)]
      simp
  · show update _ fB _ (fB + 2 ^ d + p) = _
    rw [update_neq _ _ _ _ (by omega), dqSt_copy G _ _ _ _ hp]
  · show update _ fB _ q = _
    rw [update_neq _ _ _ _ (by omega)]

/-- the first copies, written -/
theorem cpFirst_fwd (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv pv z : Nat) :
    Gate.applyNat (cpFirst d ab (fB + 2 ^ d))
        (Nat.testBit (dqSt W pb ps sl ss fB cb d fv 0 pv z)) =
      Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR 0 z ab d) pv z) := by
  have hps := Nat.pow_succ 2 d
  have hpd := Nat.two_pow_pos d
  have haf := G.haf
  have htgt : ∀ j, j < d → fB + 2 ^ d ≤ fB + 2 ^ d + 2 ^ j - 1 ∧
      fB + 2 ^ d + 2 ^ j - 1 < fB + 2 ^ (d + 1) - 1 := by
    intro j hj
    have := slot_band (fB := fB) hj (Nat.two_pow_pos j)
    omega
  refine dqSt_gate G _ _ _ _ _ _ _ (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · rw [cpFirst_off _ _ _ _ (fun j hj ↦ by have := htgt j hj; omega), dqSt_flag G _ _ _ _ hi]
  · obtain ⟨m, s, hm, hs, rfl⟩ := blk_cover d p hp
    have hpm := Nat.two_pow_pos m
    rw [cvR_bits 0 z ab hm hs, Nat.zero_min, Nat.pow_zero]
    by_cases hs0 : s = 0
    · subst hs0
      rw [show fB + 2 ^ d + (2 ^ m - 1 + 0) = fB + 2 ^ d + 2 ^ m - 1 by omega,
        cpFirst_at _ _ _ _ (fun i hi j hj ↦ by have := htgt j hj; omega) hm,
        show fB + 2 ^ d + 2 ^ m - 1 = fB + 2 ^ d + (2 ^ m - 1 + 0) by omega,
        dqSt_copy G _ _ _ _ (blk_lt hm hs), dqSt_addr G _ _ _ _ hm, Nat.zero_testBit]
      simp
    · rw [cpFirst_off _ _ _ _ (fun j hj he ↦ by
          have hpj := Nat.two_pow_pos j
          have := slot_inj (cB := fB + 2 ^ d) (m := m) (m' := j) (i := s) (i' := 0) hs hpj
            (by omega)
          omega),
        dqSt_copy G _ _ _ _ (blk_lt hm hs), Nat.zero_testBit,
        decide_eq_false (by omega : ¬ s < 1)]
      simp
  · rw [cpFirst_off _ _ _ _ (fun j hj ↦ by have := htgt j hj; omega)]

/-- the first copies, cleared -/
theorem cpFirst_bwd (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv pv z : Nat) :
    Gate.applyNat (cpFirst d ab (fB + 2 ^ d))
        (Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR 0 z ab d) pv z)) =
      Nat.testBit (dqSt W pb ps sl ss fB cb d fv 0 pv z) := by
  have hps := Nat.pow_succ 2 d
  have hpd := Nat.two_pow_pos d
  have haf := G.haf
  have htgt : ∀ j, j < d → fB + 2 ^ d ≤ fB + 2 ^ d + 2 ^ j - 1 ∧
      fB + 2 ^ d + 2 ^ j - 1 < fB + 2 ^ (d + 1) - 1 := by
    intro j hj
    have := slot_band (fB := fB) hj (Nat.two_pow_pos j)
    omega
  refine dqSt_gate G _ _ _ _ _ _ _ (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · rw [cpFirst_off _ _ _ _ (fun j hj ↦ by have := htgt j hj; omega), dqSt_flag G _ _ _ _ hi]
  · obtain ⟨m, s, hm, hs, rfl⟩ := blk_cover d p hp
    have hpm := Nat.two_pow_pos m
    rw [Nat.zero_testBit]
    by_cases hs0 : s = 0
    · subst hs0
      rw [show fB + 2 ^ d + (2 ^ m - 1 + 0) = fB + 2 ^ d + 2 ^ m - 1 by omega,
        cpFirst_at _ _ _ _ (fun i hi j hj ↦ by have := htgt j hj; omega) hm,
        show fB + 2 ^ d + 2 ^ m - 1 = fB + 2 ^ d + (2 ^ m - 1 + 0) by omega,
        dqSt_copy G _ _ _ _ (blk_lt hm hs), dqSt_addr G _ _ _ _ hm, cvR_bits 0 z ab hm hs,
        Nat.zero_min, Nat.pow_zero]
      simp
    · rw [cpFirst_off _ _ _ _ (fun j hj he ↦ by
          have hpj := Nat.two_pow_pos j
          have := slot_inj (cB := fB + 2 ^ d) (m := m) (m' := j) (i := s) (i' := 0) hs hpj
            (by omega)
          omega),
        dqSt_copy G _ _ _ _ (blk_lt hm hs), cvR_bits 0 z ab hm hs, Nat.zero_min, Nat.pow_zero,
        decide_eq_false (by omega : ¬ s < 1)]
      simp
  · rw [cpFirst_off _ _ _ _ (fun j hj ↦ by have := htgt j hj; omega)]

/-- the copies a round leaves alone hold the same after it as before -/
theorem cvR_keep {r m s : Nat} (h : ¬ (r < m ∧ 2 ^ r ≤ s ∧ s < 2 ^ (r + 1))) :
    decide (s < 2 ^ min r m) = decide (s < 2 ^ min (r + 1) m) := by
  by_cases hrm : r < m
  · have := Nat.pow_succ 2 r
    rw [Nat.min_eq_left (by omega : r ≤ m), Nat.min_eq_left (by omega : r + 1 ≤ m)]
    exact decide_eq_decide.mpr ⟨fun h' ↦ by omega, fun h' ↦ by omega⟩
  · rw [Nat.min_eq_right (by omega : m ≤ r), Nat.min_eq_right (by omega : m ≤ r + 1)]

/-- a round's action on a state: flags, the wires outside the band, and the copies by slot -/
theorem cpRound_frame (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv cv pv z r : Nat) :
    (∀ i, i < 2 ^ d → Gate.applyNat (cpRound d (fB + 2 ^ d) r)
        (Nat.testBit (dqSt W pb ps sl ss fB cb d fv cv pv z)) (fB + i) = fv.testBit i) ∧
    (∀ q, (q < fB ∨ fB + 2 ^ (d + 1) - 1 ≤ q) → Gate.applyNat (cpRound d (fB + 2 ^ d) r)
        (Nat.testBit (dqSt W pb ps sl ss fB cb d fv cv pv z)) q =
          (dqSt W pb ps sl ss fB cb d fv cv pv z).testBit q) := by
  have hps := Nat.pow_succ 2 d
  have hpd := Nat.two_pow_pos d
  have htgt : ∀ m, r < m → m < d → ∀ i, i < 2 ^ r →
      fB + 2 ^ d ≤ fB + 2 ^ d + 2 ^ m - 1 + 2 ^ r + i ∧
        fB + 2 ^ d + 2 ^ m - 1 + 2 ^ r + i < fB + 2 ^ (d + 1) - 1 := by
    intro m hrm hm i hi
    have := slot_band (fB := fB) hm (dbl_lt hrm hi)
    omega
  refine ⟨fun i hi ↦ ?_, fun q hq ↦ ?_⟩
  · rw [cpRound_off _ _ _ _ (fun m hrm hm i' hi' ↦ by have := htgt m hrm hm i' hi'; omega),
      dqSt_flag G _ _ _ _ hi]
  · rw [cpRound_off _ _ _ _ (fun m hrm hm i' hi' ↦ by have := htgt m hrm hm i' hi'; omega)]

/-- doubling round `r`, forward -/
theorem cpRound_fwd (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv pv z r : Nat) :
    Gate.applyNat (cpRound d (fB + 2 ^ d) r)
        (Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR r z ab d) pv z)) =
      Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR (r + 1) z ab d) pv z) := by
  have hpd := Nat.two_pow_pos d
  obtain ⟨hF, hO⟩ := cpRound_frame G fv (cvR r z ab d) pv z r
  refine dqSt_gate G _ _ _ _ _ _ _ hF (fun p hp ↦ ?_) hO
  obtain ⟨m, s, hm, hs, rfl⟩ := blk_cover d p hp
  have hpm := Nat.two_pow_pos m
  rw [show fB + 2 ^ d + (2 ^ m - 1 + s) = fB + 2 ^ d + 2 ^ m - 1 + s by omega,
    cvR_bits (r + 1) z ab hm hs]
  by_cases hT : r < m ∧ 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)
  · obtain ⟨h1, h2, h3⟩ := hT
    have hpr := Nat.pow_succ 2 r
    rw [cpRound_tgt d _ r _ h1 hm h2 h3, dqSt_slotR G r _ _ _ hm hs,
      dqSt_slotR G r _ _ _ hm (by omega : s - 2 ^ r < 2 ^ m),
      Nat.min_eq_left (by omega : r ≤ m), Nat.min_eq_left (by omega : r + 1 ≤ m),
      decide_eq_false (by omega : ¬ s < 2 ^ r), decide_eq_true (by omega : s - 2 ^ r < 2 ^ r),
      decide_eq_true h3]
    simp
  · rw [cpRound_keep d _ r _ hs hT, dqSt_slotR G r _ _ _ hm hs, cvR_keep hT]

/-- doubling round `r`, undone -/
theorem cpRound_bwd (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv pv z r : Nat) :
    Gate.applyNat (cpRound d (fB + 2 ^ d) r)
        (Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR (r + 1) z ab d) pv z)) =
      Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR r z ab d) pv z) := by
  have hpd := Nat.two_pow_pos d
  obtain ⟨hF, hO⟩ := cpRound_frame G fv (cvR (r + 1) z ab d) pv z r
  refine dqSt_gate G _ _ _ _ _ _ _ hF (fun p hp ↦ ?_) hO
  obtain ⟨m, s, hm, hs, rfl⟩ := blk_cover d p hp
  have hpm := Nat.two_pow_pos m
  rw [show fB + 2 ^ d + (2 ^ m - 1 + s) = fB + 2 ^ d + 2 ^ m - 1 + s by omega,
    cvR_bits r z ab hm hs]
  by_cases hT : r < m ∧ 2 ^ r ≤ s ∧ s < 2 ^ (r + 1)
  · obtain ⟨h1, h2, h3⟩ := hT
    have hpr := Nat.pow_succ 2 r
    rw [cpRound_tgt d _ r _ h1 hm h2 h3, dqSt_slotR G (r + 1) _ _ _ hm hs,
      dqSt_slotR G (r + 1) _ _ _ hm (by omega : s - 2 ^ r < 2 ^ m),
      Nat.min_eq_left (by omega : r ≤ m), Nat.min_eq_left (by omega : r + 1 ≤ m),
      decide_eq_false (by omega : ¬ s < 2 ^ r),
      decide_eq_true (by omega : s - 2 ^ r < 2 ^ (r + 1)), decide_eq_true h3]
    simp
  · rw [cpRound_keep d _ r _ hs hT, dqSt_slotR G (r + 1) _ _ _ hm hs, cvR_keep hT]

/-- **the copy tree**: every copy of every address bit, from a clear copy band -/
theorem cpGate_state (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv pv z : Nat) :
    Gate.applyNat (cpGate d ab (fB + 2 ^ d))
        (Nat.testBit (dqSt W pb ps sl ss fB cb d fv 0 pv z)) =
      Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR (d - 1) z ab d) pv z) := by
  show Gate.applyNat (ascGate (cpRound d (fB + 2 ^ d)) (d - 1))
    (Gate.applyNat (cpFirst d ab (fB + 2 ^ d)) _) = _
  rw [cpFirst_fwd G]
  exact ascGate_states (cpRound d (fB + 2 ^ d))
    (fun r ↦ Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR r z ab d) pv z)) (d - 1)
    (fun r _ ↦ cpRound_fwd G fv pv z r)

/-- **the copy tree undone**: the copy band clear again -/
theorem cpInvGate_state (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv pv z : Nat) :
    Gate.applyNat (cpInvGate d ab (fB + 2 ^ d))
        (Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR (d - 1) z ab d) pv z)) =
      Nat.testBit (dqSt W pb ps sl ss fB cb d fv 0 pv z) := by
  show Gate.applyNat (cpFirst d ab (fB + 2 ^ d))
    (Gate.applyNat (ascGate (fun t ↦ cpRound d (fB + 2 ^ d) (d - 2 - t)) (d - 1)) _) = _
  have h := ascGate_states (fun t ↦ cpRound d (fB + 2 ^ d) (d - 2 - t))
    (fun t ↦ Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR (d - 1 - t) z ab d) pv z)) (d - 1)
    (fun t ht ↦ by
      show Gate.applyNat (cpRound d (fB + 2 ^ d) (d - 2 - t))
        (Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR (d - 1 - t) z ab d) pv z)) =
          Nat.testBit (dqSt W pb ps sl ss fB cb d fv (cvR (d - 1 - (t + 1)) z ab d) pv z)
      rw [show d - 1 - t = d - 2 - t + 1 by omega, show d - 1 - (t + 1) = d - 2 - t by omega]
      exact cpRound_bwd G fv pv z (d - 2 - t))
  simp only [Nat.sub_zero, Nat.sub_self] at h
  rw [h]
  exact cpFirst_bwd G fv pv z

/-- **level `j`** moves the flag `2^j` places up when address bit `j` is set -/
theorem lv_state (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (pv z : Nat) {j : Nat}
    (hj : j < d) :
    Gate.applyNat (lvGate j fB (fB + 2 ^ d))
        (Nat.testBit (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl j z) (cvR (d - 1) z ab d) pv z)) =
      Nat.testBit
        (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl (j + 1) z) (cvR (d - 1) z ab d) pv z) := by
  have hp := Nat.pow_succ 2 j
  have hpsd := Nat.pow_succ 2 d
  have hpj := Nat.two_pow_pos j
  have hpd := Nat.two_pow_pos d
  have hjd : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj
  have he := getRegN_lt z ab j
  have he' := getRegN_lt z ab (j + 1)
  have hsucc := getRegN_succ z ab j
  have hsep : fB + 2 ^ (j + 1) ≤ fB + 2 ^ d + 2 ^ j - 1 ∨ fB + 2 ^ d + 2 ^ (j + 1) - 1 ≤ fB :=
    Or.inl (by omega)
  have hflag : ∀ i, i < 2 ^ d →
      (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl j z) (cvR (d - 1) z ab d) pv z).testBit (fB + i) =
        (z.testBit ctl && decide (getRegN z ab j = i)) := by
    intro i hi
    rw [dqSt_flag G _ _ _ _ hi]
    exact testBit_fwN d _ hi
  have hcopy : ∀ k, k < 2 ^ j →
      (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl j z) (cvR (d - 1) z ab d) pv z).testBit
        (fB + 2 ^ d + 2 ^ j - 1 + k) = z.testBit (ab + j) := by
    intro k hk
    rw [dqSt_slotR G _ _ _ _ hj hk, Nat.min_eq_right (by omega : j ≤ d - 1), decide_eq_true hk,
      Bool.and_true]
  refine dqSt_gate G _ _ _ _ _ _ _ (fun i hi ↦ ?_) (fun p hp' ↦ ?_) (fun q hq ↦ ?_)
  · have htgt : (fvJ d ab ctl (j + 1) z).testBit i =
        (z.testBit ctl && decide (getRegN z ab (j + 1) = i)) := testBit_fwN d _ hi
    rw [htgt]
    by_cases h1 : i < 2 ^ j
    · rw [lvGate_lo j fB _ _ hsep h1, hflag i hi,
        show fB + 2 ^ j + i = fB + (2 ^ j + i) by omega, hflag (2 ^ j + i) (by omega),
        hcopy i h1, decide_eq_false (by omega : ¬ getRegN z ab j = 2 ^ j + i), hsucc]
      by_cases ha : z.testBit (ab + j)
      · have hb : bitN z (ab + j) = 1 := by unfold bitN; rw [ite_eq_left ha]
        rw [hb, ha, decide_eq_false (by omega : ¬ getRegN z ab j + 1 * 2 ^ j = i)]
        simp
      · have hb : bitN z (ab + j) = 0 := by unfold bitN; rw [ite_eq_right ha]
        rw [hb, Nat.zero_mul, Nat.add_zero]
        simp [ha]
    · by_cases h2 : i < 2 ^ (j + 1)
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 2 ^ j ∧ i = 2 ^ j + k := ⟨i - 2 ^ j, by omega, by omega⟩
        rw [show fB + (2 ^ j + k) = fB + 2 ^ j + k by omega, lvGate_hi j fB _ _ hsep hk,
          show fB + 2 ^ j + k = fB + (2 ^ j + k) by omega, hflag (2 ^ j + k) hi,
          hflag k (by omega), hcopy k hk,
          decide_eq_false (by omega : ¬ getRegN z ab j = 2 ^ j + k), hsucc]
        by_cases ha : z.testBit (ab + j)
        · have hb : bitN z (ab + j) = 1 := by unfold bitN; rw [ite_eq_left ha]
          rw [hb, ha, show decide (getRegN z ab j + 1 * 2 ^ j = 2 ^ j + k) =
            decide (getRegN z ab j = k) from
              decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩]
          simp
        · have hb : bitN z (ab + j) = 0 := by unfold bitN; rw [ite_eq_right ha]
          rw [hb, Nat.zero_mul, Nat.add_zero,
            decide_eq_false (by omega : ¬ getRegN z ab j = 2 ^ j + k)]
          simp [ha]
      · rw [lvGate_off j fB _ _ (Or.inr (by omega)), hflag i hi,
          decide_eq_false (by omega : ¬ getRegN z ab j = i),
          decide_eq_false (by omega : ¬ getRegN z ab (j + 1) = i)]
  · rw [lvGate_off j fB _ _ (Or.inr (by omega)), dqSt_copy G _ _ _ _ hp']
  · rw [lvGate_off j fB _ _ (by omega)]

/-- **all the levels**: the flag of the address, under the control -/
theorem lvAll_state (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (pv z : Nat) :
    Gate.applyNat (ascGate (fun j ↦ lvGate j fB (fB + 2 ^ d)) d)
        (Nat.testBit (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) (cvR (d - 1) z ab d) pv z)) =
      Nat.testBit
        (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z) (cvR (d - 1) z ab d) pv z) :=
  ascGate_states (fun j ↦ lvGate j fB (fB + 2 ^ d))
    (fun j ↦ Nat.testBit
      (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl j z) (cvR (d - 1) z ab d) pv z)) d
    (fun _j hj ↦ lv_state G pv z hj)

/-- **un-level `j`'s CNOTs**: the flag back at the low `j` address bits' place, its copy
`2^j` places up still set when address bit `j` is -/
theorem ul_state (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (cv pv z : Nat) {j : Nat}
    (hj : j < d) :
    Gate.applyNat (ulGate j fB)
        (Nat.testBit (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl (j + 1) z) cv pv z)) =
      Nat.testBit (dqSt W pb ps sl ss fB cb d (fvU d ab ctl j 0 z) cv pv z) := by
  have hp := Nat.pow_succ 2 j
  have hpsd := Nat.pow_succ 2 d
  have hpj := Nat.two_pow_pos j
  have hpd := Nat.two_pow_pos d
  have hjd : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj
  have he := getRegN_lt z ab j
  have he' := getRegN_lt z ab (j + 1)
  have hsucc := getRegN_succ z ab j
  have hflag : ∀ i, i < 2 ^ d →
      (dqSt W pb ps sl ss fB cb d (fvJ d ab ctl (j + 1) z) cv pv z).testBit (fB + i) =
        (z.testBit ctl && decide (getRegN z ab (j + 1) = i)) := by
    intro i hi
    rw [dqSt_flag G _ _ _ _ hi]
    exact testBit_fwN d _ hi
  refine dqSt_gate G _ _ _ _ _ _ _ (fun i hi ↦ ?_) (fun p hp' ↦ ?_) (fun q hq ↦ ?_)
  · have htgt : (fvU d ab ctl j 0 z).testBit i =
        (z.testBit ctl && (decide (getRegN z ab j = i) ||
          (decide (0 ≤ getRegN z ab j) && z.testBit (ab + j) &&
            decide (getRegN z ab j + 2 ^ j = i)))) := testBit_fwN d _ hi
    rw [htgt]
    by_cases h1 : i < 2 ^ j
    · rw [ulGate_lo j fB _ h1, hflag i hi, show fB + 2 ^ j + i = fB + (2 ^ j + i) by omega,
        hflag (2 ^ j + i) (by omega), hsucc,
        decide_eq_false (by omega : ¬ getRegN z ab j + 2 ^ j = i)]
      by_cases ha : z.testBit (ab + j)
      · have hb : bitN z (ab + j) = 1 := by unfold bitN; rw [ite_eq_left ha]
        rw [hb, decide_eq_false (by omega : ¬ getRegN z ab j + 1 * 2 ^ j = i),
          show decide (getRegN z ab j + 1 * 2 ^ j = 2 ^ j + i) = decide (getRegN z ab j = i) from
            decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩]
        simp
      · have hb : bitN z (ab + j) = 0 := by unfold bitN; rw [ite_eq_right ha]
        rw [hb, Nat.zero_mul, Nat.add_zero,
          decide_eq_false (by omega : ¬ getRegN z ab j = 2 ^ j + i)]
        simp
    · rw [ulGate_off j fB _ (Or.inr (by omega)), hflag i hi, hsucc]
      by_cases ha : z.testBit (ab + j)
      · have hb : bitN z (ab + j) = 1 := by unfold bitN; rw [ite_eq_left ha]
        rw [hb, ha, decide_eq_false (by omega : ¬ getRegN z ab j = i),
          show decide (getRegN z ab j + 1 * 2 ^ j = i) = decide (getRegN z ab j + 2 ^ j = i) from
            decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩]
        simp
      · have hb : bitN z (ab + j) = 0 := by unfold bitN; rw [ite_eq_right ha]
        rw [hb, Nat.zero_mul, Nat.add_zero, decide_eq_false (by omega : ¬ getRegN z ab j = i)]
        simp [ha]
  · rw [ulGate_off j fB _ (Or.inr (by omega)), dqSt_copy G _ _ _ _ hp']
  · rw [ulGate_off j fB _ (by omega)]

/-! ### Well typed, and off the records -/

theorem cx_wt (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    Gate.WellTyped dim (Gate.CX ctl fB) := by
  have := Nat.two_pow_pos d
  have := Nat.pow_succ 2 d
  have := G.hcf; have := G.hfc; have := G.hcc; have := G.hcbd
  exact ⟨by omega, by omega, by omega⟩

theorem cx_gin (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    gIn (fun q ↦ q < cb ∨ cb + 2 ^ d - 1 ≤ q) (Gate.CX ctl fB) := by
  have := Nat.two_pow_pos d
  have := Nat.pow_succ 2 d
  have := G.hfc; have := G.hcc
  exact ⟨Or.inl (by omega), Or.inl (by omega)⟩

theorem cpFirst_wt (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    Gate.WellTyped dim (cpFirst d ab (fB + 2 ^ d)) := by
  have hpd := Nat.two_pow_pos d
  have := G.haf; have := G.hac; have := G.hfc; have := G.hcbd
  refine ascGate_wellTyped _ (by omega) d (fun k hk ↦ ?_)
  have := slot_band (fB := fB) hk (Nat.two_pow_pos k)
  exact ⟨by omega, by omega, by omega⟩

theorem cpFirst_gin (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    gIn (fun q ↦ q < cb ∨ cb + 2 ^ d - 1 ≤ q) (cpFirst d ab (fB + 2 ^ d)) := by
  have := G.hac; have := G.hfc
  refine gIn_ascGate _ _ d (fun k hk ↦ ?_)
  have := slot_band (fB := fB) hk (Nat.two_pow_pos k)
  exact ⟨Or.inl (by omega), Or.inl (by omega)⟩

theorem cpRound_wt (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (r : Nat) :
    Gate.WellTyped dim (cpRound d (fB + 2 ^ d) r) := by
  have hpd := Nat.two_pow_pos d
  have := G.hfc; have := G.hcbd
  refine ascGate_wellTyped _ (by omega) (d - 1 - r) (fun j hj ↦ ?_)
  refine ascGate_wellTyped _ (by omega) (2 ^ r) (fun i hi ↦ ?_)
  have h1 := slot_band (fB := fB) (show r + 1 + j < d by omega)
    (dbl_lt (show r < r + 1 + j by omega) hi)
  have h2 := dbl_lt (show r < r + 1 + j by omega) (Nat.two_pow_pos r)
  have h3 := slot_band (fB := fB) (show r + 1 + j < d by omega) (show i < 2 ^ (r + 1 + j) by omega)
  exact ⟨by omega, by omega, by omega⟩

theorem cpRound_gin (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (r : Nat) :
    gIn (fun q ↦ q < cb ∨ cb + 2 ^ d - 1 ≤ q) (cpRound d (fB + 2 ^ d) r) := by
  have := G.hfc
  refine gIn_ascGate _ _ (d - 1 - r) (fun j hj ↦ ?_)
  refine gIn_ascGate _ _ (2 ^ r) (fun i hi ↦ ?_)
  have h1 := slot_band (fB := fB) (show r + 1 + j < d by omega)
    (dbl_lt (show r < r + 1 + j by omega) hi)
  have h2 := dbl_lt (show r < r + 1 + j by omega) (Nat.two_pow_pos r)
  have h3 := slot_band (fB := fB) (show r + 1 + j < d by omega) (show i < 2 ^ (r + 1 + j) by omega)
  exact ⟨Or.inl (by omega), Or.inl (by omega)⟩

theorem cpGate_wt (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    Gate.WellTyped dim (cpGate d ab (fB + 2 ^ d)) := by
  have := Nat.two_pow_pos d
  have := G.hcbd; have := G.hcc
  exact ⟨cpFirst_wt G,
    ascGate_wellTyped _ (show 0 < dim by omega) (d - 1) (fun r _ ↦ cpRound_wt G r)⟩

theorem cpGate_gin (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    gIn (fun q ↦ q < cb ∨ cb + 2 ^ d - 1 ≤ q) (cpGate d ab (fB + 2 ^ d)) :=
  ⟨cpFirst_gin G, gIn_ascGate _ _ (d - 1) (fun r _ ↦ cpRound_gin G r)⟩

theorem cpInvGate_wt (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    Gate.WellTyped dim (cpInvGate d ab (fB + 2 ^ d)) := by
  have := Nat.two_pow_pos d
  have := G.hcbd; have := G.hcc
  exact ⟨ascGate_wellTyped _ (show 0 < dim by omega) (d - 1)
    (fun t _ ↦ cpRound_wt G (d - 2 - t)), cpFirst_wt G⟩

theorem cpInvGate_gin (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    gIn (fun q ↦ q < cb ∨ cb + 2 ^ d - 1 ≤ q) (cpInvGate d ab (fB + 2 ^ d)) :=
  ⟨gIn_ascGate _ _ (d - 1) (fun t _ ↦ cpRound_gin G (d - 2 - t)), cpFirst_gin G⟩

/-- the level's own geometry, inside the lookup's -/
theorem DQGeom.lv (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) {j : Nat} (hj : j < d) :
    LVGeom dim j fB (fB + 2 ^ d) := by
  have hp := Nat.pow_succ 2 j
  have hpsd := Nat.pow_succ 2 d
  have hpj := Nat.two_pow_pos j
  have hjd : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj
  have := G.hfc; have := G.hcbd
  exact ⟨Or.inl (by omega), by omega, by omega⟩

theorem lvAll_wt (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    Gate.WellTyped dim (ascGate (fun j ↦ lvGate j fB (fB + 2 ^ d)) d) := by
  have := Nat.two_pow_pos d
  have := G.hcbd; have := G.hcc
  exact ascGate_wellTyped _ (show 0 < dim by omega) d (fun j hj ↦ lv_wellTyped (G.lv hj))

theorem lvAll_gin (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) :
    gIn (fun q ↦ q < cb ∨ cb + 2 ^ d - 1 ≤ q)
      (ascGate (fun j ↦ lvGate j fB (fB + 2 ^ d)) d) := by
  have hpsd := Nat.pow_succ 2 d
  have := G.hfc
  refine gIn_ascGate _ _ d (fun j hj ↦ ?_)
  have hp := Nat.pow_succ 2 j
  have hpj := Nat.two_pow_pos j
  have hjd : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj
  exact ⟨gIn_ccxLevel _ _ _ _ _ _ _ (2 ^ j) (fun k hk ↦
      ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩),
    gIn_cxLevel _ _ _ _ _ (2 ^ j) (fun k hk ↦ ⟨Or.inl (by omega), Or.inl (by omega)⟩)⟩

theorem ulGate_wt (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) {j : Nat} (hj : j < d) :
    Gate.WellTyped dim (ulGate j fB) := by
  have hp := Nat.pow_succ 2 j
  have hpsd := Nat.pow_succ 2 d
  have hjd : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj
  have hpd := Nat.two_pow_pos d
  have := G.hfc; have := G.hcbd; have := G.hcc
  exact cxLevel_wellTyped dim _ _ _ _ (show 0 < dim by omega) (2 ^ j)
    (fun k hk ↦ ⟨by omega, by omega, by omega⟩)

theorem ulGate_gin (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) {j : Nat} (hj : j < d) :
    gIn (fun q ↦ q < cb ∨ cb + 2 ^ d - 1 ≤ q) (ulGate j fB) := by
  have hp := Nat.pow_succ 2 j
  have hpsd := Nat.pow_succ 2 d
  have hjd : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj
  have := G.hfc
  exact gIn_cxLevel _ _ _ _ _ (2 ^ j) (fun k hk ↦ ⟨Or.inl (by omega), Or.inl (by omega)⟩)

end States

#verify_clean cpRound_at
#verify_clean cxOn_state
#verify_clean cxOff_state
#verify_clean cpGate_state
#verify_clean cpInvGate_state
#verify_clean lvAll_state
#verify_clean ul_state

end FormalRV.Audit.CainXu2026.CxDQ
