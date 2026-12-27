import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab2
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeLoop3Pair

/-!
# The third loop on the unit's master label

This module covers the third loop on labels: a label clean on the loop's zeroed bands (`Zero3`) is the
loop's input label at its canonical member `canon3` (its spectator word, its rail-1 dlog word), so the loop
admits it (`l3_cadm`). On the unit's master label, at reading `k`, the loop's output label is the master
label holding the loop's residue and the reading (`l3_move`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open HoareLoop3Coherent (lab0 lab0_ite savedN spanN S0 Idx)

/-- the bands the third loop's input label clears -/
def Zero3 (w : String → Nat) (q : Nat) : Prop :=
  (w "recBase" ≤ q ∧ q < w "recBase" + savedN w) ∨ (w "cb" ≤ q ∧ q < w "cb" + spanN w) ∨
    (w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ (2 * w "w3")) ∨
    (w "addrBase" ≤ q ∧ q < w "addrBase" + 2 * w "w3") ∨
    (w "helpBase" ≤ q ∧ q < w "helpBase" + (w "addrBase" - w "helpBase")) ∨
    (w "resBase" ≤ q ∧ q < w "resBase" + (w "helpBase" - w "resBase"))

/-- the third loop's canonical member of a label -/
noncomputable def canon3 (w : String → Nat) (f : Nat → Bool) : Idx :=
  (bitWord f (w "dim"), bitWord (fun k ↦ f (w "dlogBase" + 1 + 3 * k)) (w "W3a" * w "w3"))

/-- a label clean on the loop's zeroed bands is admitted by the loop -/
theorem l3_cadm (w : String → Nat) (f : Nat → Bool)
    (hz : ∀ q, q < w "dim" → Zero3 w q → f q = false) :
    CAdm (dim := w "dim") (S0 w) (fun p ↦ lab0 w p.1 p.2) (canon3 w) f := by
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (bitWord_lt _ _),
    Finset.mem_range.mpr (bitWord_lt _ _)⟩, fun q hq ↦ ?_⟩
  show lab0 w (canon3 w f).1 (canon3 w f).2 q = f q
  rw [lab0_ite]
  by_cases hZ : Zero3 w q
  · rw [hz q hq hZ]
    unfold Zero3 at hZ
    rcases hZ with hZ | hZ | hZ | hZ | hZ | hZ <;>
      simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
  · unfold Zero3 at hZ
    simp (disch := omega) only [ite_eq_right]
    by_cases hr : w "dlogBase" + 1 ≤ q ∧ q < w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") ∧
        (q - (w "dlogBase" + 1)) % 3 = 0
    · rw [ite_eq_left hr]
      unfold canon3
      rw [testBit_bitWord _ _ _ (by omega)]
      congr 1
      omega
    · rw [ite_eq_right hr, ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
      exact testBit_bitWord _ _ _ hq

/-- a word written on a list of distinct wires, read at a wire -/
theorem writeBits_list (L : List Nat) (hL : L.Nodup) (x : Nat) (f : Nat → Bool) (q : Nat) :
    writeBits L x f q = if q ∈ L then x.testBit (L.idxOf q) else f q := by
  split_ifs with hq
  · exact HoareLoop3Coherent.writeBits_nodup_at L hL x f q hq
  · exact HoareLoop3Coherent.writeBits_notMem L x f q hq

open HoareLoop3Coherent (outLab mzB endN givenW)
open HoareUnloop3Coherent (clearBand_ite1 clearBand_ite3)
open HoareConstAddCoherent (writeBits_ite1 writeBits_ite3)

/-- the third loop's output label, band by band -/
theorem outLab_ite (w : String → Nat) (hL : (givenW w).Nodup) (py r z d q : Nat) :
    outLab w py r z d q =
      if mzB w ≤ q ∧ q < mzB w + (w "ell" + 1) then false
      else if q ∈ givenW w then r.testBit ((givenW w).idxOf q)
      else if w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ (2 * w "w3") then false
      else if w "addrBase" ≤ q ∧ q < w "addrBase" + 2 * w "w3" then false
      else if w "helpBase" ≤ q ∧ q < w "helpBase" + (w "addrBase" - w "helpBase") then false
      else if w "resBase" + 3 * (w "ell" + 1) ≤ q ∧ q < w "resBase" + 3 * (w "ell" + 1) +
          (w "helpBase" - (w "resBase" + 3 * (w "ell" + 1))) then false
      else if w "resBase" + 2 ≤ q ∧ q < w "resBase" + 2 + 3 * (w "ell" + 1) ∧
          (q - (w "resBase" + 2)) % 3 = 0 then false
      else if w "resBase" + 1 ≤ q ∧ q < w "resBase" + 1 + 3 * (w "ell" + 1) ∧
          (q - (w "resBase" + 1)) % 3 = 0 then py.testBit ((q - (w "resBase" + 1)) / 3)
      else if w "resBase" ≤ q ∧ q < w "resBase" + 3 * (w "ell" + 1) ∧
          (q - w "resBase") % 3 = 0 then false
      else if w "dlogBase" + 1 ≤ q ∧ q < w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") ∧
          (q - (w "dlogBase" + 1)) % 3 = 0 then d.testBit ((q - (w "dlogBase" + 1)) / 3)
      else if endN w ≤ q ∧ q < endN w + (w "dim" - endN w) then
        (z / 2 ^ endN w).testBit (q - endN w)
      else if 0 ≤ q ∧ q < 0 + w "cb" then z.testBit (q - 0) else false := by
  simp only [outLab, clearBand_ite1, clearBand_ite3, writeBits_ite1, writeBits_ite3,
    writeBits_list _ hL]

/-! ### The third loop on the unit's master label -/

/-- the third loop's call values, against the unit's -/
structure L3Rel (v w : String → Nat) : Prop where
  dim : w "dim" = v "dim"
  dlog : w "dlogBase" = v "dlogBase"
  res : w "resBase" = v "resBase"
  help : w "helpBase" = v "helpBase"
  addr : w "addrBase" = v "addrBase"
  pp : w "ppBase" = v "ppBase"
  ell : w "ell" = v "ell"
  w3 : w "w3" = v "w3"
  W3a : w "W3a" = v "W3a"
  cb : w "cb" = cb3 v
  recb : w "recBase" = rb v
  span : cb3 v + spanN w = cb4 v
  saved : savedN w ≤ rs v
  pp_top : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top"
  addr_pp : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  dlogw : v "W3a" * v "w3" ≤ v "D"
  mz : mzB w + (v "ell" + 1) = cb4 v
  mz_lo : cb3 v ≤ mzB w
  nodup : (givenW w).Nodup
  wpos : ∀ q ∈ givenW w, (rb v ≤ q ∧ q < rb v + savedN w) ∨ (cb3 v ≤ q ∧ q < mzB w)

section l3
variable (v w : String → Nat) (h : OPGeo v) (R : L3Rel v w) (z y d e : Nat)
include h R

theorem cb34 : v "cb" ≤ cb3 v ∧ cb4 v ≤ v "cb" + pW v := by
  unfold cb4 cb3 cb2 pW; omega

theorem rb_ge : v "cb" + (v "P" - v "i") * pW v ≤ rb v := by
  have := h.recs_fit; unfold rb; omega

/-- the given records lie above the workspace -/
theorem wpos_top (q : Nat) (hq : q ∈ givenW w) : v "top" ≤ q := by
  have := h.top_cb; have hc := cb34 v w h R; have hr := rb_ge v w h R
  rcases R.wpos q hq with h1 | h1 <;> omega

/-- the master label is clean on the third loop's zeroed bands -/
theorem l3_zero (q : Nat) (hZ : Zero3 w q) :
    oneLab v (givenW w) z y d e 0 0 q = false := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb; have := h.rb_top
  have hc := cb34 v w h R; have hr := rb_ge v w h R; have hb := one_prime_band v h
  have := R.pp_top; have := R.addr_pp; have := R.saved; have := R.span
  have := Nat.two_pow_pos (2 * v "w3")
  unfold oneLab
  by_cases hW : q ∈ givenW w
  · rw [ite_eq_left hW, Nat.zero_testBit]
  rw [ite_eq_right hW]
  unfold Zero3 at hZ
  rw [R.recb, R.cb, R.pp, R.w3, R.addr, R.help, R.res] at hZ
  rcases hZ with hZ | hZ | hZ | hZ | hZ | hZ <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self, Nat.zero_testBit]

/-- the master label off the residue band and the given records does not read those words -/
theorem one_off_res (r r' m m' q : Nat) (hW : q ∉ givenW w)
    (hq : ¬ (v "resBase" ≤ q ∧ q < v "helpBase")) :
    oneLab v (givenW w) z y d e r m q = oneLab v (givenW w) z y d e r' m' q := by
  unfold oneLab
  rw [ite_eq_right hW, ite_eq_right hW]
  split_ifs <;> rfl

/-- at reading `k` the third loop's output label at its canonical member is the master label
holding the loop's residue and the reading -/
theorem l3_move (k py : Nat) (hpy : py < 2 ^ (v "ell" + 1)) (q : Nat) (hq : q < v "dim") :
    outLab w py k (canon3 w (oneLab v (givenW w) z y d e 0 0)).1
        (canon3 w (oneLab v (givenW w) z y d e 0 0)).2 q =
      oneLab v (givenW w) z y d e py k q := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb; have := h.rb_top
  have hc := cb34 v w h R; have hr := rb_ge v w h R; have hb := one_prime_band v h
  have := R.pp_top; have := R.addr_pp; have := R.saved; have := R.span; have := R.dlogw
  have := R.mz; have := R.mz_lo
  have p2 := Nat.two_pow_pos (2 * v "w3")
  set f := oneLab v (givenW w) z y d e 0 0 with hf
  have hz' : ∀ q', q' < v "dim" → (canon3 w f).1.testBit q' = f q' := fun q' hq' ↦ by
    show (bitWord f (w "dim")).testBit q' = f q'
    exact testBit_bitWord _ _ _ (by rw [R.dim]; exact hq')
  have hd' : ∀ c, c < v "W3a" * v "w3" → (canon3 w f).2.testBit c = d.testBit c := by
    intro c hc'
    show (bitWord (fun k ↦ f (w "dlogBase" + 1 + 3 * k)) (w "W3a" * w "w3")).testBit c = _
    rw [testBit_bitWord _ _ _ (by rw [R.W3a, R.w3]; exact hc'), R.dlog]
    have hn : v "dlogBase" + 1 + 3 * c ∉ givenW w := fun hm ↦ by
      have := wpos_top v w h R _ hm; omega
    rw [hf]
    unfold oneLab
    rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega)]
    congr 1
    omega
  have hend : endN w = cb4 v := by
    unfold HoareLoop3Coherent.endN; rw [R.cb, R.span]
  rw [outLab_ite w R.nodup, hend]
  simp only [R.dim, R.dlog, R.res, R.help, R.addr, R.pp, R.ell, R.w3, R.W3a, R.cb]
  by_cases hmz : mzB w ≤ q ∧ q < mzB w + (v "ell" + 1)
  · have hnW : q ∉ givenW w := fun hm ↦ by
      rcases R.wpos q hm with h1 | h1 <;> omega
    rw [ite_eq_left hmz]
    unfold oneLab
    rw [ite_eq_right hnW]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
  rw [ite_eq_right hmz]
  by_cases hW : q ∈ givenW w
  · rw [ite_eq_left hW]
    unfold oneLab
    rw [ite_eq_left hW]
  rw [ite_eq_right hW]
  by_cases hlow : q < cb3 v
  · by_cases hres : v "resBase" ≤ q ∧ q < v "helpBase"
    · unfold oneLab
      rw [ite_eq_right hW]
      by_cases hhi : v "resBase" + 3 * (v "ell" + 1) ≤ q
      · have hbit : py.testBit ((q - v "resBase") / 3) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hpy (Nat.pow_le_pow_right (by norm_num)
            (by omega)))
        simp (disch := omega) only [ite_eq_left, ite_eq_right, hbit, ite_self]
      · have h3 := Nat.mod_lt (q - v "resBase") (show 0 < 3 by norm_num)
        rcases (show (q - v "resBase") % 3 = 0 ∨ (q - v "resBase") % 3 = 1 ∨
            (q - v "resBase") % 3 = 2 by omega) with hm | hm | hm
        · simp (disch := omega) only [ite_eq_left, ite_eq_right]
        · simp (disch := omega) only [ite_eq_left, ite_eq_right]
          congr 1
          omega
        · simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · by_cases hband : (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3")) ∨
          (v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3") ∨
          (v "helpBase" ≤ q ∧ q < v "helpBase" + (v "addrBase" - v "helpBase"))
      · unfold oneLab
        rw [ite_eq_right hW]
        rcases hband with hb' | hb' | hb' <;> simp (disch := omega) only [ite_eq_left, ite_eq_right]
      · by_cases hrail : v "dlogBase" + 1 ≤ q ∧ q < v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") ∧
            (q - (v "dlogBase" + 1)) % 3 = 0
        · have hcell : (q - (v "dlogBase" + 1)) / 3 < v "W3a" * v "w3" := by omega
          simp (disch := omega) only [ite_eq_left, ite_eq_right]
          rw [hd' _ hcell]
          unfold oneLab
          rw [ite_eq_right hW]
          simp (disch := omega) only [ite_eq_left, ite_eq_right]
          congr 1
          omega
        · simp (disch := omega) only [ite_eq_left, ite_eq_right]
          rw [Nat.sub_zero, hz' q hq, hf]
          exact one_off_res v w h R z y d e 0 py 0 k q hW hres
  · by_cases hmid : q < cb4 v
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      unfold oneLab
      rw [ite_eq_right hW]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · simp (disch := omega) only [ite_eq_left, ite_eq_right]
      rw [Nat.testBit_div_two_pow, show q - cb4 v + cb4 v = q by omega, hz' q hq, hf]
      exact one_off_res v w h R z y d e 0 py 0 k q hW (by omega)

end l3

#verify_clean l3_cadm
#verify_clean l3_zero
#verify_clean l3_move
#verify_clean outLab_ite

end FormalRV.Audit.Gidney2025.OnePrimeFramed
