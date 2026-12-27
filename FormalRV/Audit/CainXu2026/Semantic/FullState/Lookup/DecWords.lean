import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.DecodedQrom
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.GateFrame
import FormalRV.QParamSpec.Basis.AscGateFrame

/-!
# Decoded lookup: words and states, bit by bit

This module defines the words of Cain–Xu's decoded lookup and reads them bit by bit. It covers the copy
band's blocks (`blk_lt`, `blk_cover`, `blk_inj`), the copy-band values `cvN` and `cvR` (after `r` doubling
rounds), the flag values `fwN`, `fvJ` (after `j` levels) and `fvU` (inside an un-level), and the lookup's
states `dqSt`: flag value, copy value and the entry XORed into the positions over the cleared input. Its
lemmas read `dqSt` by region (`dq_cases`, `dqSt_flag`, `dqSt_copy`, `dqSt_pos`, `dqSt_slot`), show when a
word is such a state (`eq_dqSt`, `dqSt_gate`) and that the cleared input is one (`dqSt_zero`). `DecLevel`
builds on it.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The decoded lookup's words

The lookup's body walks one family of words: the cleared input, with a flag value in the flag
band, a copy value in the copy band and an entry XORed into the positions (`dqSt`). This module
has those words bit by bit, the blocks of the copy band, and the values the stages leave: the
copies after each doubling round (`cvR`), the flags after each level (`fvJ`) and inside each
un-level (`fvU`). -/

namespace FormalRV.Audit.CainXu2026.CxDQ

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open GEWordContract

/-! ### The copy band's blocks

The copies of address bit `m` are the `2^m` slots from `2^m - 1` on. -/

theorem blk_lt {m d i : Nat} (hm : m < d) (hi : i < 2 ^ m) : 2 ^ m - 1 + i < 2 ^ d - 1 := by
  have h1 : 2 ^ (m + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hm
  have h2 := Nat.pow_succ 2 m
  omega

/-- every slot of the copy band is one copy of one address bit -/
theorem blk_cover : ∀ (d p : Nat), p < 2 ^ d - 1 → ∃ m i, m < d ∧ i < 2 ^ m ∧ p = 2 ^ m - 1 + i
  | 0, p, h => by simp at h
  | d + 1, p, h => by
    by_cases hp : p < 2 ^ d - 1
    · obtain ⟨m, i, hm, hi, e⟩ := blk_cover d p hp
      exact ⟨m, i, by omega, hi, e⟩
    · have := Nat.pow_succ 2 d
      have := Nat.two_pow_pos d
      exact ⟨d, p - (2 ^ d - 1), by omega, by omega, by omega⟩

theorem blk_inj {m m' i i' : Nat} (hi : i < 2 ^ m) (hi' : i' < 2 ^ m')
    (h : 2 ^ m - 1 + i = 2 ^ m' - 1 + i') : m = m' ∧ i = i' := by
  rcases Nat.lt_trichotomy m m' with hlt | heq | hgt
  · have := blk_lt hlt hi; omega
  · subst heq; exact ⟨rfl, by omega⟩
  · have := blk_lt hgt hi'; omega

/-- a bit times the all-ones word of `m` places -/
theorem testBit_bitMask (z x m k : Nat) :
    (bitN z x * (2 ^ m - 1)).testBit k = (z.testBit x && decide (k < m)) := by
  unfold bitN
  by_cases h : z.testBit x
  · rw [ite_eq_left h, Nat.one_mul, Nat.testBit_two_pow_sub_one, h, Bool.true_and]
  · rw [ite_eq_right h, Nat.zero_mul, Nat.zero_testBit]
    simp [h]

/-! ### The copy band's value -/

/-- the copy band holding the first `wd m` copies of each address bit `m < d` -/
def cvN (wd : Nat → Nat) (z ab : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => cvN wd z ab d ||| ((bitN z (ab + d) * (2 ^ wd d - 1)) <<< (2 ^ d - 1))

theorem cvN_high (wd : Nat → Nat) (hwd : ∀ m, wd m ≤ 2 ^ m) (z ab : Nat) :
    ∀ d j, 2 ^ d - 1 ≤ j → (cvN wd z ab d).testBit j = false
  | 0, j, _ => Nat.zero_testBit j
  | d + 1, j, h => by
    have := Nat.pow_succ 2 d
    have := Nat.two_pow_pos d
    have := hwd d
    show (cvN wd z ab d ||| _).testBit j = false
    rw [Nat.testBit_or, cvN_high wd hwd z ab d j (by omega), Nat.testBit_shiftLeft,
      testBit_bitMask, decide_eq_false (by omega : ¬ (j - (2 ^ d - 1) < wd d))]
    simp

theorem cvN_bits (wd : Nat → Nat) (hwd : ∀ m, wd m ≤ 2 ^ m) (z ab : Nat) :
    ∀ d m i, m < d → i < 2 ^ m →
      (cvN wd z ab d).testBit (2 ^ m - 1 + i) = (z.testBit (ab + m) && decide (i < wd m))
  | 0, m, i, h, _ => by omega
  | d + 1, m, i, hm, hi => by
    show (cvN wd z ab d ||| _).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_bitMask]
    by_cases hmd : m = d
    · subst hmd
      rw [cvN_high wd hwd z ab m _ (by omega),
        decide_eq_true (by omega : 2 ^ m - 1 + i ≥ 2 ^ m - 1),
        show 2 ^ m - 1 + i - (2 ^ m - 1) = i by omega]
      simp
    · have := blk_lt (show m < d by omega) hi
      rw [cvN_bits wd hwd z ab d m i (by omega) hi,
        decide_eq_false (by omega : ¬ (2 ^ m - 1 + i ≥ 2 ^ d - 1))]
      simp

/-- the copy band after `r` doubling rounds: `2^(min r m)` copies of address bit `m` -/
def cvR (r z ab d : Nat) : Nat := cvN (fun m ↦ 2 ^ min r m) z ab d

theorem cvR_wd (r m : Nat) : 2 ^ min r m ≤ 2 ^ m :=
  Nat.pow_le_pow_right (by decide) (Nat.min_le_right r m)

theorem cvR_bits (r z ab : Nat) {d m i : Nat} (hm : m < d) (hi : i < 2 ^ m) :
    (cvR r z ab d).testBit (2 ^ m - 1 + i) = (z.testBit (ab + m) && decide (i < 2 ^ min r m)) :=
  cvN_bits _ (cvR_wd r) z ab d m i hm hi

/-- the upper half of a doubling: slot `2^r + i` of a block above `r` -/
theorem dbl_lt {r m i : Nat} (hrm : r < m) (hi : i < 2 ^ r) : 2 ^ r + i < 2 ^ m := by
  have h1 : 2 ^ (r + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hrm
  have h2 := Nat.pow_succ 2 r
  omega

/-- two copy wires are one wire only as the same copy of the same address bit -/
theorem slot_inj {cB m m' i i' : Nat} (hi : i < 2 ^ m) (hi' : i' < 2 ^ m')
    (h : cB + 2 ^ m - 1 + i = cB + 2 ^ m' - 1 + i') : m = m' ∧ i = i' := by
  have := Nat.two_pow_pos m
  have := Nat.two_pow_pos m'
  exact blk_inj hi hi' (by omega)

/-! ### Flag values -/

/-- a flag value bit by bit: bit `i < 2^d` is `p i` -/
def fwN (d : Nat) (p : Nat → Bool) : Nat := bitWord p (2 ^ d)

theorem testBit_fwN (d : Nat) (p : Nat → Bool) {i : Nat} (hi : i < 2 ^ d) :
    (fwN d p).testBit i = p i :=
  testBit_bitWord p (2 ^ d) i hi

/-- the flags after `j` levels: the control, at the place the low `j` address bits name -/
def fvJ (d ab ctl j z : Nat) : Nat :=
  fwN d (fun i ↦ z.testBit ctl && decide (getRegN z ab j = i))

/-- the flags inside un-level `j`, after its CNOTs and `k` of its cells: the flag of the low
`j` address bits, and its copy `2^j` places up while address bit `j` is set and its cell has
not run -/
def fvU (d ab ctl j k z : Nat) : Nat :=
  fwN d (fun i ↦ z.testBit ctl && (decide (getRegN z ab j = i) ||
    (decide (k ≤ getRegN z ab j) && z.testBit (ab + j) &&
      decide (getRegN z ab j + 2 ^ j = i))))

/-! ### The states -/

/-- the lookup's states: flag value `fv`, copy value `cv`, the entry `pv` XORed into the
positions, over the cleared input -/
def dqSt (W pb ps sl ss fB cb d fv cv pv z : Nat) : Nat :=
  posXorN pb ps sl ss
    (setRegN (setRegN (dqPreN fB cb d z) fB (2 ^ d) fv) (fB + 2 ^ d) (2 ^ d - 1) cv) pv W

/-- the wires by region: flags, copies, positions, the rest -/
theorem dq_cases (W pb ps sl ss fB d : Nat) (P : Nat → Prop)
    (hf : ∀ i, i < 2 ^ d → P (fB + i))
    (hc : ∀ p, p < 2 ^ d - 1 → P (fB + 2 ^ d + p))
    (hp : ∀ m, m < W → P (posWireN pb ps sl ss m))
    (ho : ∀ q, (q < fB ∨ fB + 2 ^ (d + 1) - 1 ≤ q) →
      (∀ m, m < W → q ≠ posWireN pb ps sl ss m) → P q) (q : Nat) : P q := by
  have := Nat.pow_succ 2 d
  have := Nat.two_pow_pos d
  by_cases h3 : ∃ m, m < W ∧ q = posWireN pb ps sl ss m
  · obtain ⟨m, hm, rfl⟩ := h3
    exact hp m hm
  · push_neg at h3
    by_cases h1 : fB ≤ q ∧ q < fB + 2 ^ d
    · have e : q = fB + (q - fB) := by omega
      rw [e]
      exact hf _ (by omega)
    · by_cases h2 : fB + 2 ^ d ≤ q ∧ q < fB + 2 ^ (d + 1) - 1
      · have e : q = fB + 2 ^ d + (q - (fB + 2 ^ d)) := by omega
        rw [e]
        exact hc _ (by omega)
      · exact ho q (by omega) h3

theorem dqPre_off {fB cb d z q : Nat} (h1 : q < fB ∨ fB + 2 ^ (d + 1) - 1 ≤ q)
    (h2 : q < cb ∨ cb + 2 ^ d - 1 ≤ q) : (dqPreN fB cb d z).testBit q = z.testBit q := by
  have := Nat.two_pow_pos d
  have := Nat.two_pow_pos (d + 1)
  unfold dqPreN
  rw [testBit_setRegN_out (by omega), testBit_setRegN_out (by omega)]

theorem dqPre_rec {fB cb d z q : Nat} (h1 : cb ≤ q) (h2 : q < cb + 2 ^ d - 1) :
    (dqPreN fB cb d z).testBit q = false := by
  have := Nat.two_pow_pos d
  unfold dqPreN
  rw [testBit_setRegN_in (by omega) (by omega), Nat.zero_testBit]

section Bits

variable {dim W pb ps sl ss d ab fB ctl cb : Nat}

/-- a position wire is outside the flag and copy band -/
theorem DQGeom.pos_off (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) {m : Nat} (hm : m < W) :
    posWireN pb ps sl ss m < fB ∨ fB + 2 ^ (d + 1) - 1 ≤ posWireN pb ps sl ss m := by
  by_contra h
  exact G.hfl m hm (posWireN pb ps sl ss m - fB) (by omega) (by omega)

theorem dqSt_flag (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv cv pv z : Nat) {i : Nat}
    (hi : i < 2 ^ d) :
    (dqSt W pb ps sl ss fB cb d fv cv pv z).testBit (fB + i) = fv.testBit i := by
  have := Nat.pow_succ 2 d
  unfold dqSt
  rw [testBit_posXorN_off _ _ _ _ _ _ W _ (fun m hm he ↦ G.hfl m hm i (by omega) he.symm),
    testBit_setRegN_out (by omega), testBit_setRegN_in (by omega) (by omega),
    Nat.add_sub_cancel_left]

theorem dqSt_copy (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv cv pv z : Nat) {p : Nat}
    (hp : p < 2 ^ d - 1) :
    (dqSt W pb ps sl ss fB cb d fv cv pv z).testBit (fB + 2 ^ d + p) = cv.testBit p := by
  have := Nat.pow_succ 2 d
  unfold dqSt
  rw [testBit_posXorN_off _ _ _ _ _ _ W _
      (fun m hm he ↦ G.hfl m hm (2 ^ d + p) (by omega) (by omega)),
    testBit_setRegN_in (by omega) (by omega), Nat.add_sub_cancel_left]

theorem dqSt_pos (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv cv pv z : Nat) {m : Nat}
    (hm : m < W) :
    (dqSt W pb ps sl ss fB cb d fv cv pv z).testBit (posWireN pb ps sl ss m) =
      xor (z.testBit (posWireN pb ps sl ss m)) (pv.testBit m) := by
  have := Nat.pow_succ 2 d
  have := Nat.two_pow_pos d
  have h1 := G.hcb m hm
  have h3 := G.pos_off hm
  unfold dqSt
  rw [testBit_posXorN_at _ _ _ _ _ _ W m G.hinj hm, testBit_setRegN_out (by omega),
    testBit_setRegN_out (by omega), dqPre_off h3 (Or.inl h1)]

theorem dqSt_other (fv cv pv z : Nat) {q : Nat} (hq : q < fB ∨ fB + 2 ^ (d + 1) - 1 ≤ q)
    (hpos : ∀ m, m < W → q ≠ posWireN pb ps sl ss m) :
    (dqSt W pb ps sl ss fB cb d fv cv pv z).testBit q = (dqPreN fB cb d z).testBit q := by
  have := Nat.pow_succ 2 d
  have := Nat.two_pow_pos d
  unfold dqSt
  rw [testBit_posXorN_off _ _ _ _ _ _ W q hpos, testBit_setRegN_out (by omega),
    testBit_setRegN_out (by omega)]

theorem dqSt_ctl (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv cv pv z : Nat) :
    (dqSt W pb ps sl ss fB cb d fv cv pv z).testBit ctl = z.testBit ctl := by
  rw [dqSt_other fv cv pv z G.hcf (fun m hm ↦ (G.hctl m hm).symm),
    dqPre_off G.hcf (Or.inl G.hcc)]

theorem dqSt_addr (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv cv pv z : Nat) {j : Nat}
    (hj : j < d) :
    (dqSt W pb ps sl ss fB cb d fv cv pv z).testBit (ab + j) = z.testBit (ab + j) := by
  have h1 := G.haf
  have h2 := G.hac
  rw [dqSt_other fv cv pv z (by omega) (fun m hm ↦ (G.hadr m hm j hj).symm),
    dqPre_off (by omega) (by omega)]

theorem dqSt_rec (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv cv pv z : Nat) {q : Nat}
    (h1 : cb ≤ q) (h2 : q < cb + 2 ^ d - 1) :
    (dqSt W pb ps sl ss fB cb d fv cv pv z).testBit q = false := by
  have h3 := G.hfc
  rw [dqSt_other fv cv pv z (by omega) (fun m hm ↦ by have := G.hcb m hm; omega),
    dqPre_rec h1 h2]

/-- copy `i` of address bit `m`, at the wire the gates name -/
theorem dqSt_slot (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (wd : Nat → Nat)
    (hwd : ∀ m, wd m ≤ 2 ^ m) (fv pv z : Nat) {m i : Nat} (hm : m < d) (hi : i < 2 ^ m) :
    (dqSt W pb ps sl ss fB cb d fv (cvN wd z ab d) pv z).testBit (fB + 2 ^ d + 2 ^ m - 1 + i) =
      (z.testBit (ab + m) && decide (i < wd m)) := by
  have := Nat.two_pow_pos m
  have := Nat.two_pow_pos d
  rw [show fB + 2 ^ d + 2 ^ m - 1 + i = fB + 2 ^ d + (2 ^ m - 1 + i) by omega,
    dqSt_copy G _ _ _ _ (blk_lt hm hi), cvN_bits wd hwd z ab d m i hm hi]

/-- copy `i` of address bit `m` after `r` doubling rounds -/
theorem dqSt_slotR (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (r fv pv z : Nat) {m i : Nat}
    (hm : m < d) (hi : i < 2 ^ m) :
    (dqSt W pb ps sl ss fB cb d fv (cvR r z ab d) pv z).testBit (fB + 2 ^ d + 2 ^ m - 1 + i) =
      (z.testBit (ab + m) && decide (i < 2 ^ min r m)) :=
  dqSt_slot G _ (cvR_wd r) fv pv z hm hi

theorem dqSt_lt (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (fv cv pv : Nat) {z : Nat}
    (hz : z < 2 ^ dim) : dqSt W pb ps sl ss fB cb d fv cv pv z < 2 ^ dim := by
  have := Nat.pow_succ 2 d
  have := Nat.two_pow_pos d
  have := G.hfc
  have := G.hcbd
  unfold dqSt dqPreN
  exact posXorN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega))
    (by omega)) (by omega)) (fun i hi ↦ by have := G.hcb i hi; omega)

/-- a gate tree that leaves the positions and every wire outside the band alone, on a state:
its bits there are the state its flags and copies name -/
theorem dqSt_gate (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (g : Gate)
    (fv cv pv fv' cv' z : Nat)
    (hf : ∀ i, i < 2 ^ d →
      Gate.applyNat g (Nat.testBit (dqSt W pb ps sl ss fB cb d fv cv pv z)) (fB + i) =
        fv'.testBit i)
    (hc : ∀ p, p < 2 ^ d - 1 →
      Gate.applyNat g (Nat.testBit (dqSt W pb ps sl ss fB cb d fv cv pv z)) (fB + 2 ^ d + p) =
        cv'.testBit p)
    (ho : ∀ q, (q < fB ∨ fB + 2 ^ (d + 1) - 1 ≤ q) →
      Gate.applyNat g (Nat.testBit (dqSt W pb ps sl ss fB cb d fv cv pv z)) q =
        (dqSt W pb ps sl ss fB cb d fv cv pv z).testBit q) :
    Gate.applyNat g (Nat.testBit (dqSt W pb ps sl ss fB cb d fv cv pv z)) =
      Nat.testBit (dqSt W pb ps sl ss fB cb d fv' cv' pv z) := by
  funext q
  refine dq_cases W pb ps sl ss fB d (fun q ↦
    Gate.applyNat g (Nat.testBit (dqSt W pb ps sl ss fB cb d fv cv pv z)) q =
      (dqSt W pb ps sl ss fB cb d fv' cv' pv z).testBit q) ?_ ?_ ?_ ?_ q
  · intro i hi
    beta_reduce
    rw [hf i hi, dqSt_flag G _ _ _ _ hi]
  · intro p hp
    beta_reduce
    rw [hc p hp, dqSt_copy G _ _ _ _ hp]
  · intro m hm
    beta_reduce
    rw [ho _ (G.pos_off hm), dqSt_pos G _ _ _ _ hm, dqSt_pos G _ _ _ _ hm]
  · intro q hq hpos
    beta_reduce
    rw [ho q hq, dqSt_other _ _ _ _ hq hpos, dqSt_other _ _ _ _ hq hpos]

/-- a word is the state `(fv, cv, pv)` when its bits say so -/
theorem eq_dqSt (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) {x fv cv pv z : Nat}
    (hf : ∀ i, i < 2 ^ d → x.testBit (fB + i) = fv.testBit i)
    (hc : ∀ p, p < 2 ^ d - 1 → x.testBit (fB + 2 ^ d + p) = cv.testBit p)
    (hp : ∀ m, m < W → x.testBit (posWireN pb ps sl ss m) =
      xor (z.testBit (posWireN pb ps sl ss m)) (pv.testBit m))
    (ho : ∀ q, (q < fB ∨ fB + 2 ^ (d + 1) - 1 ≤ q) →
      (∀ m, m < W → q ≠ posWireN pb ps sl ss m) →
      x.testBit q = (dqPreN fB cb d z).testBit q) :
    x = dqSt W pb ps sl ss fB cb d fv cv pv z := by
  apply Nat.eq_of_testBit_eq
  intro q
  refine dq_cases W pb ps sl ss fB d (fun q ↦
    x.testBit q = (dqSt W pb ps sl ss fB cb d fv cv pv z).testBit q) ?_ ?_ ?_ ?_ q
  · intro i hi
    beta_reduce
    rw [hf i hi, dqSt_flag G _ _ _ _ hi]
  · intro p hp'
    beta_reduce
    rw [hc p hp', dqSt_copy G _ _ _ _ hp']
  · intro m hm
    beta_reduce
    rw [hp m hm, dqSt_pos G _ _ _ _ hm]
  · intro q hq hpos
    beta_reduce
    rw [ho q hq hpos, dqSt_other _ _ _ _ hq hpos]

/-- the cleared input is the state with no flag, no copy and no entry -/
theorem dqSt_zero (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (z : Nat) :
    dqPreN fB cb d z = dqSt W pb ps sl ss fB cb d 0 0 0 z := by
  have := Nat.pow_succ 2 d
  have := Nat.two_pow_pos d
  have hfc := G.hfc
  have hband : ∀ q, fB ≤ q → q < fB + 2 ^ (d + 1) - 1 → (dqPreN fB cb d z).testBit q = false := by
    intro q h1 h2
    unfold dqPreN
    rw [testBit_setRegN_out (by omega), testBit_setRegN_in (by omega) (by omega),
      Nat.zero_testBit]
  refine eq_dqSt G (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun m hm ↦ ?_) (fun q _ _ ↦ rfl)
  · rw [hband _ (by omega) (by omega), Nat.zero_testBit]
  · rw [hband _ (by omega) (by omega), Nat.zero_testBit]
  · rw [dqPre_off (G.pos_off hm) (Or.inl (G.hcb m hm)), Nat.zero_testBit, Bool.xor_false]

end Bits

#verify_clean cvN_bits
#verify_clean dqSt_gate
#verify_clean eq_dqSt
#verify_clean dqSt_zero

end FormalRV.Audit.CainXu2026.CxDQ
