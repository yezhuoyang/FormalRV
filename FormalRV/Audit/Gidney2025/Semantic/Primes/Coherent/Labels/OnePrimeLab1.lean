import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab4

/-!
# The first loop on the unit's master label

This module covers the first loop on labels: at a label's canonical member `canon1` (its word, its exponent
word, its rail-1 dlog word) the loop's window label is the unit's master label holding the window's dlog
word (`l1_lab`), so the loop admits the master label and moves it to the master label holding the loop's new
dlog word. `L1Rel` collects the relations the step needs.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareLoop1LookupContract (recordStride)
open HoareLoop1Coherent (lab dl)

/-- the first loop's canonical member of a label: its word, its exponent word, its rail-1 dlog
word -/
noncomputable def canon1 (w : String → Nat) (f : Nat → Bool) : Nat × Nat × Nat :=
  (bitWord f (w "dim"), bitWord (fun k ↦ f (w "expBase" + k)) (w "m"),
    bitWord (fun k ↦ f (w "dlogBase" + 1 + 3 * k)) (w "D"))

/-- the first loop's call values, against the unit's -/
structure L1Rel (v w : String → Nat) (W : List Nat) : Prop where
  dim : w "dim" = v "dim"
  exp : w "expBase" = v "expBase"
  m : w "m" = v "m"
  dlog : w "dlogBase" = v "dlogBase"
  D : w "D" = v "D"
  addr : w "addrBase" = v "addrBase"
  pp : w "ppBase" = v "ppBase"
  cb : w "cb" = v "cb"
  rs : w "W1" * recordStride w = v "W1" * recordStride v
  addr_pp : v "addrBase" + w "w1" ≤ v "ppBase"
  pp_top : v "ppBase" + 2 ^ w "w1" ≤ v "top"
  wpos : ∀ q ∈ W, (rb v ≤ q ∧ q < rb v + (v "W3a" - 2) * v "W3b") ∨ (cb3 v ≤ q ∧ q < cb4 v)

section l1
variable (v w : String → Nat) (W : List Nat) (h : OPGeo v) (R : L1Rel v w W) (z y d : Nat)
include h R

theorem l1_bands : cb2 v = v "cb" + v "W1" * recordStride v ∧ cb2 v ≤ cb3 v ∧ cb3 v ≤ cb4 v ∧
    cb4 v ≤ v "cb" + pW v := by
  unfold cb4 cb3 cb2 pW; omega

/-- the third loop's records lie above the workspace, off the first loop's record band -/
theorem l1_wtop (q : Nat) (hq : q ∈ W) :
    v "top" ≤ q ∧ ¬ (v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v) := by
  have := h.top_cb; have hr := rb_ge' v h; have hb := one_prime_band v h
  have hc := l1_bands v w W h R
  rcases R.wpos q hq with h1 | h1 <;> omega

/-- the master label's canonical exponent word is its exponent word -/
theorem canon1_y (d e r k : Nat) (hy : y < 2 ^ v "m") :
    (canon1 w (oneLab v W z y d e r k)).2.1 = y := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < v "m"
  · show (bitWord _ _).testBit c = _
    rw [testBit_bitWord _ _ _ (by rw [R.m]; exact hc), R.exp]
    have hn : v "expBase" + c ∉ W := fun hm ↦ by
      have := (l1_wtop v w W h R _ hm).1; omega
    unfold oneLab
    rw [ite_eq_right hn]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    congr 1
    omega
  · have hlt : (canon1 w (oneLab v W z y d e r k)).2.1 < 2 ^ c :=
      lt_of_lt_of_le (bitWord_lt _ _) (Nat.pow_le_pow_right (by norm_num) (by rw [R.m]; omega))
    rw [Nat.testBit_lt_two_pow hlt,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- the master label's canonical dlog word is its dlog word -/
theorem canon1_x (e r k : Nat) (hd : d < 2 ^ v "D") :
    (canon1 w (oneLab v W z y d e r k)).2.2 = d := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < v "D"
  · show (bitWord _ _).testBit c = _
    rw [testBit_bitWord _ _ _ (by rw [R.D]; exact hc), R.dlog]
    have hn : v "dlogBase" + 1 + 3 * c ∉ W := fun hm ↦ by
      have := (l1_wtop v w W h R _ hm).1; omega
    unfold oneLab
    rw [ite_eq_right hn]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    congr 1
    omega
  · have hlt : (canon1 w (oneLab v W z y d e r k)).2.2 < 2 ^ c :=
      lt_of_lt_of_le (bitWord_lt _ _) (Nat.pow_le_pow_right (by norm_num) (by rw [R.D]; omega))
    rw [Nat.testBit_lt_two_pow hlt,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- the first loop's window-`j` label at the master label's canonical member is the master
label holding the window's dlog word -/
theorem l1_lab (tanf : Nat → Nat) (e r k j : Nat) (hd : d < 2 ^ v "D") (hy : y < 2 ^ v "m")
    (hX : dl w tanf j d y < 2 ^ v "D") (q : Nat) (hq : q < v "dim") :
    lab w tanf (fun s ↦ (canon1 w (oneLab v W z y d e r k)).1.testBit s)
        (canon1 w (oneLab v W z y d e r k)).2.2 (canon1 w (oneLab v W z y d e r k)).2.1 j q =
      oneLab v W z y (dl w tanf j d y) e r k q := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb
  have hb := one_prime_band v h; have hc := l1_bands v w W h R
  have := R.addr_pp; have := R.pp_top
  have p2 := Nat.two_pow_pos (w "w1")
  rw [canon1_x v w W h R z y d e r k hd, canon1_y v w W h R z y d e r k hy]
  set f := oneLab v W z y d e r k with hf
  have hz' : (canon1 w f).1.testBit q = f q := by
    show (bitWord f (w "dim")).testBit q = f q
    exact testBit_bitWord _ _ _ (by rw [R.dim]; exact hq)
  have hoff (hq' : ¬ (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D")) :
      f q = oneLab v W z y (dl w tanf j d y) e r k q := by
    rw [hf]
    unfold oneLab
    split_ifs <;> first | rfl | (rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hd
      (Nat.pow_le_pow_right (by norm_num) (by omega))), Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (by omega)))])
  unfold lab
  simp only [R.exp, R.m, R.dlog, R.D, R.addr, R.pp, R.cb, R.rs]
  by_cases hW : q ∈ W
  · have ht := l1_wtop v w W h R q hW
    simp (disch := omega) only [ite_eq_right]
    show (canon1 w f).1.testBit q = _
    rw [hz', hf]
    unfold oneLab
    rw [ite_eq_left hW, ite_eq_left hW]
  · split_ifs
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · show (canon1 w f).1.testBit q = _
      rw [hz']
      exact hoff (by omega)

end l1

#verify_clean canon1_y
#verify_clean canon1_x
#verify_clean l1_lab

end FormalRV.Audit.Gidney2025.OnePrimeFramed
