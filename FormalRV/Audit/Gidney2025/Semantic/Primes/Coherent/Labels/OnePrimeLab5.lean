import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab4
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopRow

/-!
# The fourth loop on the unit's master label

This module covers the fourth loop on labels: at a label's canonical member `canon4` (its word, the rail-1
residue word, the rail-1 accumulator word) the loop's member label is the unit's master label with the
accumulator word replaced (`l4_lab`), so the loop admits the master label and moves it to the master label
holding the loop's new accumulator.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareLoop4StepCoherent (lab0 onRail railIdx)
open HoareLoop4Admission (stepSize)
open HoareLoop4StepCells (zr)

/- the fourth loop's spectator word, `z` with the loop's record region clear, is
`HoareLoop4StepCells.zr`. -/

/-- the fourth loop's canonical member of a label: its word, its rail-1 residue word, its
rail-1 accumulator word -/
noncomputable def canon4 (w : String → Nat) (f : Nat → Bool) : Nat × Nat × Nat :=
  (bitWord f (w "dim"), bitWord (fun k ↦ f (w "resBase" + 1 + 3 * k)) (w "ell" + 1),
    bitWord (fun k ↦ f (w "accBase" + 1 + 3 * k)) (w "f" + 1))

/-- the fourth loop's call values, against the unit's -/
structure L4Rel (v w : String → Nat) (W : List Nat) : Prop where
  dim : w "dim" = v "dim"
  acc : w "accBase" = v "accBase"
  res : w "resBase" = v "resBase"
  addr : w "addrBase" = v "addrBase"
  pp : w "ppBase" = v "ppBase"
  f : w "f" = v "f"
  ell : w "ell" = v "ell"
  cb : w "cb" = cb4 v
  band : w "W4" * stepSize w = HoareUnloop3RecordSource.fourthWidth v
  W4pos : 0 < w "W4"
  res_pad : v "resBase" + 3 * (w "W4" * w "w4") ≤ v "top"
  addr_pp : v "addrBase" + w "w4" ≤ v "ppBase"
  pp_top : v "ppBase" + 2 ^ w "w4" ≤ v "top"
  wpos : ∀ q ∈ W, (rb v ≤ q ∧ q < rb v + (v "W3a" - 2) * v "W3b") ∨ (cb3 v ≤ q ∧ q < cb4 v)

section l4
variable (v w : String → Nat) (W : List Nat) (h : OPGeo v) (R : L4Rel v w W) (z y d : Nat)
include h R

theorem l4_bands : v "cb" ≤ cb3 v ∧ cb3 v ≤ cb4 v ∧ cb4 v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb" + pW v := by
  unfold cb4 cb3 cb2 pW; omega

/-- the third loop's records lie above the workspace, off the fourth loop's record band -/
theorem l4_wtop (q : Nat) (hq : q ∈ W) : v "top" ≤ q ∧ ¬ (cb4 v ≤ q ∧ q < cb4 v + HoareUnloop3RecordSource.fourthWidth v) := by
  have := h.top_cb; have hr := rb_ge' v h; have hb := one_prime_band v h
  have hc := l4_bands v w W h R
  rcases R.wpos q hq with h1 | h1 <;> omega

/-- the master label's canonical residue word is its residue word -/
theorem canon4_res (e py k : Nat) (hpy : py < 2 ^ (v "ell" + 1)) :
    (canon4 w (oneLab v W z y d e py k)).2.1 = py := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < v "ell" + 1
  · show (bitWord _ _).testBit c = _
    rw [testBit_bitWord _ _ _ (by rw [R.ell]; exact hc), R.res]
    have hn : v "resBase" + 1 + 3 * c ∉ W := fun hm ↦ by
      have := (l4_wtop v w W h R _ hm).1; omega
    unfold oneLab
    rw [ite_eq_right hn]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    congr 1
    omega
  · have hlt : (canon4 w (oneLab v W z y d e py k)).2.1 < 2 ^ c :=
      lt_of_lt_of_le (bitWord_lt _ _) (Nat.pow_le_pow_right (by norm_num) (by rw [R.ell]; omega))
    rw [Nat.testBit_lt_two_pow hlt,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hpy (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- the master label's canonical accumulator word is its accumulator word -/
theorem canon4_acc (e py k : Nat) (he : e < 2 ^ (v "f" + 1)) :
    (canon4 w (oneLab v W z y d e py k)).2.2 = e := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < v "f" + 1
  · show (bitWord _ _).testBit c = _
    rw [testBit_bitWord _ _ _ (by rw [R.f]; exact hc), R.acc]
    have hn : v "accBase" + 1 + 3 * c ∉ W := fun hm ↦ by
      have := (l4_wtop v w W h R _ hm).1; omega
    unfold oneLab
    rw [ite_eq_right hn]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    congr 1
    omega
  · have hlt : (canon4 w (oneLab v W z y d e py k)).2.2 < 2 ^ c :=
      lt_of_lt_of_le (bitWord_lt _ _) (Nat.pow_le_pow_right (by norm_num) (by rw [R.f]; omega))
    rw [Nat.testBit_lt_two_pow hlt,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- the fourth loop's member label at the master label's canonical member, with accumulator
`A`, is the master label holding `A` -/
theorem l4_lab (e py k A : Nat) (hpy : py < 2 ^ (v "ell" + 1)) (q : Nat) (hq : q < v "dim") :
    lab0 w (zr w (canon4 w (oneLab v W z y d e py k)).1) A
        (canon4 w (oneLab v W z y d e py k)).2.1 q = oneLab v W z y d A py k q := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb; have := h.rb_top
  have hrb := rb_ge' v h; have hb := one_prime_band v h; have hc := l4_bands v w W h R
  have := R.res_pad; have := R.addr_pp; have := R.pp_top
  have hstep : stepSize w ≤ HoareUnloop3RecordSource.fourthWidth v := R.band ▸ Nat.le_mul_of_pos_left _ R.W4pos
  have p2 := Nat.two_pow_pos (w "w4")
  rw [canon4_res v w W h R z y d e py k hpy]
  set f := oneLab v W z y d e py k with hf
  have hz' : (canon4 w f).1.testBit q = f q := by
    show (bitWord f (w "dim")).testBit q = f q
    exact testBit_bitWord _ _ _ (by rw [R.dim]; exact hq)
  have hoff (hW : q ∉ W) (hrail : ¬ (v "accBase" + 1 ≤ q ∧ q < v "accBase" + 1 + 3 * (v "f" + 1) ∧
      (q - (v "accBase" + 1)) % 3 = 0)) : f q = oneLab v W z y d A py k q := by
    rw [hf]
    unfold oneLab
    rw [ite_eq_right hW, ite_eq_right hW]
    split_ifs <;> first | rfl | (exfalso; omega)
  unfold lab0 zr
  simp only [onRail, railIdx, R.acc, R.f, R.res, R.addr, R.pp, R.cb, R.band, Nat.add_zero]
  by_cases hW : q ∈ W
  · have ht := l4_wtop v w W h R q hW
    simp (disch := omega) only [ite_eq_right]
    rw [hz', hf]
    unfold oneLab
    rw [ite_eq_left hW, ite_eq_left hW]
  · split_ifs
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
      congr 1; omega
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]
      by_cases hh : q < v "helpBase"
      · simp (disch := omega) only [ite_eq_left, ite_eq_right]; congr 1; omega
      · have hbit : py.testBit ((q - (v "resBase" + 1)) / 3) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hpy (Nat.pow_le_pow_right (by norm_num)
            (by omega)))
        rw [hbit]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · unfold oneLab; rw [ite_eq_right hW]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · rw [hz']; exact hoff hW (by omega)

end l4

#verify_clean canon4_res
#verify_clean canon4_acc
#verify_clean l4_lab

end FormalRV.Audit.Gidney2025.OnePrimeFramed
