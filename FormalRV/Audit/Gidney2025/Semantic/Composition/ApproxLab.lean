import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxReq2
import FormalRV.Audit.Gidney2025.Semantic.Composition.ScatterBandFramed

/-!
# Master labels of the approximate modexp

This module defines the approximate modexp's master label `labA`, with every record (the primes' and the
tail's) clean, and the layout `ALay` its lemmas read, and shows how the mask, the prime loop and the tail
read and rewrite it. On the prime loop's region the loop's label is the master label (`labU_labA`); on the
tail's region so is the tail's label, whatever its accumulator word (`tl_labA`); and the mask's input and
output labels, read at a master label, are that label and the label with the mask word (`lin_labA`,
`lout_labA`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.ApproxFramed

open FormalRV.QParamSpec.BasisRail
open HoareLoop4LawNumeric (bindValues)
open OnePrimeFramed (pW dAf)
open PrimesFramed (labU glab RegU vk pre dAf_vk dAf_vk_zero pre_zero labU_reg labU_spect
  wordsQ SxQ PGeo)
open TailFramed (tl RegT wordsT tl_reg tl_spect dA spT cv_ne rs_cv)
open ScatterBandFramed (lin lout wire spect wire_inj)
open HoareTailRow (tailWidth calleeValues mzBase)
open HoareLoop1LookupContract (recordStride)
open HoareDlogTables (Tables)

/-- the master label with every record clean: the exponent word `y`, the dlog rail word `d`,
the accumulator rail word `e`, the spectator word `z` elsewhere -/
def labA (u : String → Nat) (z y d e : Nat) (q : Nat) : Bool :=
  if u "expBase" ≤ q ∧ q < u "expBase" + u "m" then y.testBit (q - u "expBase")
  else if u "dlogBase" ≤ q ∧ q < u "dlogBase" + 3 * (u "D" + 2) then
    (if (q - u "dlogBase") % 3 = 1 then d.testBit ((q - u "dlogBase") / 3) else false)
  else if u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2) then
    (if (q - u "accBase") % 3 = 1 ∧ (q - u "accBase") / 3 < u "f" + 1 then
      e.testBit ((q - u "accBase") / 3) else false)
  else if u "resBase" ≤ q ∧ q < u "helpBase" then false
  else if u "helpBase" ≤ q ∧ q < u "top" then false
  else if u "cb" ≤ q ∧ q < u "cb" + (u "P" * pW u + tailWidth u) then false
  else if u "recBase" ≤ q ∧ q < u "recTop" then false
  else z.testBit q

/-- the layout the label lemmas read -/
structure ALay (u : String → Nat) : Prop where
  G : PGeo u
  crec : u "cb" + (u "P" * pW u + tailWidth u) ≤ u "recBase"
  pp : u "ppBase" + 2 ^ u "w1" ≤ u "top"
  addr : u "addrBase" + u "w1" ≤ u "ppBase"

theorem labA_off (u : String → Nat) (z y d e d' e' q : Nat)
    (hq : ¬ ((u "expBase" ≤ q ∧ q < u "expBase" + u "m") ∨
      (u "dlogBase" ≤ q ∧ q < u "dlogBase" + 3 * (u "D" + 2)) ∨
      (u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2)))) :
    labA u z y d e q = labA u z y d' e' q := by
  unfold labA
  rw [if_neg (fun h ↦ hq (Or.inl h)), if_neg (fun h ↦ hq (Or.inl h)),
    if_neg (fun h ↦ hq (Or.inr (Or.inl h))), if_neg (fun h ↦ hq (Or.inr (Or.inl h))),
    if_neg (fun h ↦ hq (Or.inr (Or.inr h))), if_neg (fun h ↦ hq (Or.inr (Or.inr h)))]

/-- on the prime loop's region, its label is the master label -/
theorem labU_labA (u : String → Nat) (L : ALay u) (z y d e q : Nat)
    (hq : RegU u (u "cb") (u "recBase") q) :
    labU u (u "cb") (u "recBase") z y d e q = labA u z y d e q := by
  have := L.G.recs; have := L.G.rec_top; have := L.crec
  unfold RegU at hq
  unfold labU labA
  split_ifs <;> first | rfl | (exfalso; omega)

theorem tv_ne' (u : String → Nat) (s : String) (h : s ≠ "cb") : tv u s = u s := tv_ne u s h

theorem rs_tv (u : String → Nat) : recordStride (tv u) = recordStride u := by
  unfold recordStride; simp (disch := decide) only [tv_ne']

theorem tw_tv (u : String → Nat) : tailWidth (tv u) = tailWidth u := by
  unfold tailWidth HoareTailRow.relStride; simp (disch := decide) only [tv_ne', rs_tv]

theorem dA_tv (TB : Tables) (u : String → Nat) (y : Nat) :
    dA TB (tv u) y = dAf TB (vk u (u "P")) y := by
  rw [dAf_vk]; unfold dA; simp (disch := decide) only [tv_ne']

/-- on the tail's region, the tail's label is the master label, whatever its accumulator word -/
theorem tl_labA (TB : Tables) (u : String → Nat) (L : ALay u) (tanf : Nat → Nat) (n z z' y e q : Nat)
    (hq : RegT (tv u) q) :
    tl TB (tv u) tanf n (z, y) q =
      labA u z' y (HoareLoop1Coherent.dl (calleeValues (tv u)) tanf n (dA TB (tv u) y) y) e q := by
  have G := L.G
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_addr; have := G.top_cb; have := L.pp; have := L.addr; have := L.crec
  have := G.pp_top; have := Nat.two_pow_pos (u "w1")
  have := TailFramed.tw_ge u
  unfold RegT at hq
  unfold tl HoareLoop1Coherent.lab spT mzBase labA
  simp (disch := decide) only [cv_ne, rs_cv, tv_ne', tv_cb, rs_tv, tw_tv] at hq ⊢
  split_ifs <;> first | rfl | (exfalso; omega)

/-- off the tail's region, a dlog word below `2^D` reads as the clean one -/
theorem labA_dlog (u : String → Nat) (z y d e q : Nat) (hd : d < 2 ^ u "D")
    (hq : ¬ RegT (tv u) q) : labA u z y d e q = labA u z y 0 e q := by
  unfold RegT at hq
  simp (disch := decide) only [tv_ne', tv_cb, tw_tv] at hq
  unfold labA
  split_ifs with h1 h2 h3 <;> first | rfl | omega |
    (rw [Nat.zero_testBit]; exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by norm_num) (by omega))))

/-- the primes' records lie off the tail's region -/
theorem pR_notT (u : String → Nat) (L : ALay u) (q : Nat) (hq : q ∈ PrimesFramed.pR u) :
    ¬ RegT (tv u) q := by
  have G := L.G
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_addr; have := G.top_cb; have := L.pp; have := L.addr; have := L.crec
  have := G.pp_top; have := Nat.two_pow_pos (u "w1")
  unfold PrimesFramed.pR at hq
  have h := of_decide_eq_true (List.mem_filter.mp hq).2
  unfold RegT
  simp (disch := decide) only [tv_ne', tv_cb, tw_tv]
  omega

/-! ### The mask -/

theorem spect_lt (dim w q : Nat) (hq : q < dim) : spect dim w q = w.testBit q := by
  unfold spect; rw [writeBits_range, if_pos hq]

/-- the mask's input label, read at a master label, is that label -/
theorem lin_labA (u : String → Nat) (L : ALay u) (z y q : Nat) (hq : q < u "dim") :
    lin (u "dim") (u "accBase") (u "maskBits") (bitWord (labA u z y 0 0) (u "dim")) q =
      labA u z y 0 0 q := by
  have G := L.G
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.mb_f
  unfold lin
  by_cases hb : ∃ i, i < u "maskBits" ∧ q = wire (u "accBase") i
  · obtain ⟨i, hi, rfl⟩ := hb
    rw [FormalRV.QParam.Ex1W.bandOverW_at _ _ _ _ i hi (wire_inj _ _), Nat.zero_testBit]
    unfold labA wire
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    split_ifs <;> simp
  · rw [FormalRV.QParam.Ex1W.bandOverW_off _ _ _ _ q (fun i hi he ↦ hb ⟨i, hi, he⟩),
      spect_lt _ _ _ hq,
      testBit_bitWord _ _ _ hq]

/-- the mask's output label, read at a master label, is the label with the mask word -/
theorem lout_labA (u : String → Nat) (L : ALay u) (z y s q : Nat) (hs : s < 2 ^ u "maskBits")
    (hq : q < u "dim") :
    lout (u "dim") (u "accBase") (u "maskBits") (bitWord (labA u z y 0 0) (u "dim")) s q =
      labA u z y 0 s q := by
  have G := L.G
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.mb_f
  unfold lout
  by_cases hb : ∃ i, i < u "maskBits" ∧ q = wire (u "accBase") i
  · obtain ⟨i, hi, rfl⟩ := hb
    rw [FormalRV.QParam.Ex1W.bandOverW_at _ _ _ _ i hi (wire_inj _ _)]
    unfold labA wire
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩,
      if_pos ⟨by omega, by omega⟩]
    congr 1; omega
  · rw [FormalRV.QParam.Ex1W.bandOverW_off _ _ _ _ q (fun i hi he ↦ hb ⟨i, hi, he⟩),
      spect_lt _ _ _ hq,
      testBit_bitWord _ _ _ hq]
    unfold labA
    split_ifs with h1 h2 h3 h4 <;> first | rfl | omega |
      (rw [Nat.zero_testBit]; symm; exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (by
          by_contra hlt
          exact hb ⟨(q - u "accBase") / 3, by omega, by unfold wire; omega⟩))))

end FormalRV.Audit.Gidney2025.ApproxFramed
