import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Top.HoareUnloop3TopBranch

/-!
# Top row's member labels and their meeting with the callees

This module gives the top row's member labels `tpIn` and `tpOut`, as its parsed `assumes` and `ensures`
writers write them at a member `(z, dlog)`, and how they meet its callees: the `assumes` label is the rounds'
`assumes` label at `z` with the tail's record region cleared (`tpIn_eq`), the rounds' `ensures` label there is
admitted by the tail (`tail_in`), and the tail's closing branch of it is the top's `ensures` label
(`tpOut_eq`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth relW)
open HoareUnloop3StepLowering (flag)
open HoareLookupWriters (clearBand)
open HoareConstAddCoherent (writeBits_ite1 writeBits_ite3)
open HoareUnloop3RoundsCells (withU2)

/-- The top's record region width: the rounds' region, the two readout words, the two
releases' records. -/
def topW (v : String → Nat) : Nat := allW v + (2 * v "ell" + 2 + 2 * relW v)

/-- A data word with the tail's record region cleared. -/
noncomputable def zT (v : String → Nat) (z : Nat) : Nat :=
  natOf (v "dim") (fun q ↦ if v "cb" + allW v ≤ q ∧ q < v "cb" + topW v then false
    else z.testBit q)

theorem zT_testBit (v : String → Nat) (z q : Nat) (hq : q < v "dim") :
    (zT v z).testBit q =
      if v "cb" + allW v ≤ q ∧ q < v "cb" + topW v then false else z.testBit q :=
  natOf_testBit _ _ _ hq

theorem zT_lt (v : String → Nat) (z : Nat) : zT v z < 2 ^ v "dim" := natOf_lt _ _

/-! ### The top's member labels -/

/-- The `assumes` label below the record band's writer. -/
noncomputable def tpInIn (T : Tables) (v : String → Nat) (z d : Nat) : Nat → Bool :=
  clearBand [slotA v] <| clearBand (strideWires (v "cb") 1 (topW v)) <|
  clearBand [flag v] <| clearBand (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "helpBase") 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  writeBits (strideWires (v "resBase" + 1) 3 (RWn v))
    (oldN T (v "w3") (v "i") d (v "W3a" - 2)) <|
  writeBits (strideWires (v "dlogBase" + 1) 3 (v "W3a" * v "w3")) d <|
  writeBits (strideWires 0 1 (v "dim")) z (fun _ ↦ false)

noncomputable def tpIn (T : Tables) (v : String → Nat) (z d : Nat) : Nat → Bool :=
  writeBits (recWires (withU2 v 0)) (v "rec") (tpInIn T v z d)

/-- The `ensures` label below the record band's writer. -/
noncomputable def tpOutIn (T : Tables) (v : String → Nat) (z d : Nat) : Nat → Bool :=
  clearBand [slotA v] <| clearBand [flag v] <|
  clearBand (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "helpBase") 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  clearBand (strideWires (v "resBase" + 1) 3 (RWn v)) <|
  writeBits (strideWires (v "dlogBase" + 1) 3 (v "W3a" * v "w3")) d <|
  writeBits (strideWires (v "cb" + topW v) 1 (v "dim" - (v "cb" + topW v)))
    (z >>> (v "cb" + topW v)) <|
  writeBits (strideWires 0 1 (v "cb")) z (fun _ ↦ false)

noncomputable def tpOut (T : Tables) (v : String → Nat) (z d : Nat) : Nat → Bool :=
  writeBits (recWires (withU2 v 0)) (v "rec") (tpOutIn T v z d)

theorem tpInIn_ite (T : Tables) (v : String → Nat) (z d q : Nat) :
    tpInIn T v z d q =
      if q = slotA v then false
      else if v "cb" ≤ q ∧ q < v "cb" + topW v then false
      else if q = flag v then false
      else if v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 2)) % 3 = 0 then false
      else if v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 1)) % 3 = 0 then false
      else if v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 0 then false
      else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3") then false
      else if v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3" then false
      else if v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * RWn v ∧
          (q - (v "resBase" + 1)) % 3 = 0 then
        (oldN T (v "w3") (v "i") d (v "W3a" - 2)).testBit ((q - (v "resBase" + 1)) / 3)
      else if v "dlogBase" + 1 ≤ q ∧ q < v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") ∧
          (q - (v "dlogBase" + 1)) % 3 = 0 then d.testBit ((q - (v "dlogBase" + 1)) / 3)
      else if 0 ≤ q ∧ q < 0 + v "dim" then z.testBit (q - 0) else false := by
  simp only [tpInIn, clearBand_one_ite, clearBand_ite1, clearBand_ite3, writeBits_ite1,
    writeBits_ite3]

theorem tpOutIn_ite (T : Tables) (v : String → Nat) (z d q : Nat) :
    tpOutIn T v z d q =
      if q = slotA v then false
      else if q = flag v then false
      else if v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 2)) % 3 = 0 then false
      else if v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 1)) % 3 = 0 then false
      else if v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 0 then false
      else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3") then false
      else if v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3" then false
      else if v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * RWn v ∧
          (q - (v "resBase" + 1)) % 3 = 0 then false
      else if v "dlogBase" + 1 ≤ q ∧ q < v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") ∧
          (q - (v "dlogBase" + 1)) % 3 = 0 then d.testBit ((q - (v "dlogBase" + 1)) / 3)
      else if v "cb" + topW v ≤ q ∧ q < v "cb" + topW v + (v "dim" - (v "cb" + topW v)) then
        (z >>> (v "cb" + topW v)).testBit (q - (v "cb" + topW v))
      else if 0 ≤ q ∧ q < 0 + v "cb" then z.testBit (q - 0) else false := by
  simp only [tpOutIn, clearBand_one_ite, clearBand_ite1, clearBand_ite3, writeBits_ite1,
    writeBits_ite3]

/-! ### Where the top's layout puts things -/

section lay
variable {T : Tables} (v : String → Nat) (tanf tb : Nat → Nat) (N : TopNum T v tanf tb)
include N

/-- Every layout fact the labels need, in the top's values. -/
theorem top_all :
    2 ≤ v "ell" ∧ 0 < v "w3" ∧ 2 ≤ v "W3a" ∧
    v "dlogBase" + 3 * (v "W3a" * v "w3") + 6 ≤ v "resBase" ∧
    v "resBase" + 3 * RWn v ≤ v "helpBase" ∧ v "ell" + 1 ≤ RWn v ∧
    v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
    v "addrBase" + 2 * v "w3" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top" ∧
    v "top" ≤ v "cb" ∧ v "cb" + topW v ≤ v "recBase" ∧
    slotA v = v "recBase" + (v "W3a" - 2) * v "W3b" ∧ slotA v < v "dim" ∧
    flag v = v "helpBase" + 3 * (v "ell" + 1) + 2 ∧
    2 * v "w3" ≤ v "W3a" * v "w3" ∧ 0 < 2 ^ (2 * v "w3") ∧
    HoareUnloop3TopLowering.base v = v "cb" + allW v ∧
    T.pr (v "i") ≤ 2 ^ v "ell" := by
  have lay := N.lay
  have hRW := RWn_ge v
  have hRc := RWn_cases v
  have e1 := lay.dlog_res; have e2 := lay.windows_D; have e3 := lay.res_help
  have e4 := lay.res_windows; have e5 := lay.band_rec; have e6 := lay.rec_top
  have e7 := lay.rec_dim
  have h2w : 2 * v "w3" ≤ v "W3a" * v "w3" := Nat.mul_le_mul_right _ lay.W3a2
  refine ⟨lay.ell2, lay.w_pos, lay.W3a2, by omega, ?_, hRW.2, lay.help_addr, lay.addr_pp,
    lay.pp_top, lay.top_cb, ?_, rfl, ?_, rfl, h2w, Nat.two_pow_pos _, rfl, N.rs.p_le⟩
  · rcases hRc with h | h <;> rw [h] <;> omega
  · unfold topW allW relW; omega
  · unfold slotA; omega

/-- The rounds' forward records lie on the saved band or between `top` and `cb`. -/
theorem top_rec_where (t : Nat) (ht : t < recNN v) :
    (v "recBase" ≤ recPosW (withU2 v 0) t ∧
        recPosW (withU2 v 0) t < v "recBase" + (v "W3a" - 2) * v "W3b") ∨
      (v "top" ≤ recPosW (withU2 v 0) t ∧ recPosW (withU2 v 0) t < v "cb") := by
  by_cases hn : v "W3a" - 2 = 0
  · exfalso; unfold recNN at ht; rw [hn, Nat.zero_mul] at ht; omega
  · exact rec_where v 0 (N.rs.trips 0 (by omega)).geo t ht

/-- A wire off the rounds' record positions is not written by the record band. -/
theorem top_rec_off (f : Nat → Bool) (q : Nat)
    (hq : q < v "top" ∨ (v "cb" ≤ q ∧ q < v "recBase")) :
    writeBits (recWires (withU2 v 0)) (v "rec") f q = f q := by
  unfold recWires
  have hn : recNN (withU2 v 0) = recNN v := rfl
  rw [hn]
  apply writeBits_map_off
  intro t ht he
  have := top_rec_where v tanf tb N t ht
  have := N.lay.top_cb; have := N.lay.band_rec
  omega

end lay

#verify_clean top_all

/-! ### The labels meet the callees -/

section meet
variable {T : Tables} (v : String → Nat) (tanf tb : Nat → Nat) (N : TopNum T v tanf tb)
include N

/-- The top's `assumes` label is the rounds' `assumes` label at `z` with the tail's record
region cleared. -/
theorem tpIn_eq (z d q : Nat) (hq : q < v "dim") : tpIn T v z d q = rsIn T v (zT v z) d q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ :=
    top_all v tanf tb N
  have hAT : allW v ≤ topW v := by unfold topW; omega
  unfold tpIn rsIn
  apply writeBits_pt
  rw [tpInIn_ite, rsInIn_ite, Nat.sub_zero, zT_testBit v z q hq]
  by_cases hr : v "cb" ≤ q ∧ q < v "cb" + topW v
  · rw [ite_eq_left hr, ite_self]
    by_cases hs : q = slotA v
    · simp only [ite_eq_left hs]
    simp only [ite_eq_right hs]
    by_cases hr' : v "cb" ≤ q ∧ q < v "cb" + allW v
    · simp only [ite_eq_left hr']
    simp only [ite_eq_right hr']
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · rw [ite_eq_right hr]
    by_cases hs : q = slotA v
    · rw [ite_eq_left hs, ite_eq_left hs]
    rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right (by omega : ¬ (v "cb" ≤ q ∧ q < v "cb" + allW v)),
      ite_eq_right (by omega : ¬ (v "cb" + allW v ≤ q ∧ q < v "cb" + topW v))]

/-- The rounds' `ensures` label at a cleared word, read on its bands. -/
theorem rsOut_zT (z d q : Nat) (hq : q < v "dim") (hnr : q < v "top" ∨
    (v "cb" ≤ q ∧ q < v "recBase")) :
    rsOut T v (zT v z) d q = rsOutIn T v (zT v z) d q := by
  unfold rsOut
  exact top_rec_off v tanf tb N _ q hnr

/-- The rounds' `ensures` label at a cleared word is admitted by the tail. -/
theorem tail_in (z d : Nat) : TailIn T v (rsOut T v (zT v z) d) d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ :=
    top_all v tanf tb N
  have hAT : allW v ≤ topW v := by unfold topW; omega
  have hdim : v "recBase" ≤ v "dim" := by omega
  refine ⟨fun k hk ↦ ?_, fun q hq1 hq2 ↦ ?_, fun t ht ↦ ?_, fun j hj ↦ ?_, fun t ht ↦ ?_,
    fun k hk ↦ ?_⟩
  · rw [rsOut_zT v tanf tb N z d _ (by omega) (Or.inl (by omega)), rsOutIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · rw [a17] at hq1 hq2
    have hq3 : q < v "cb" + topW v := by unfold topW; omega
    rw [rsOut_zT v tanf tb N z d _ (by omega) (Or.inr ⟨by omega, by omega⟩), rsOutIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
    rw [Nat.testBit_shiftRight, show v "cb" + allW v + (q - (v "cb" + allW v)) = q by omega,
      zT_testBit v z q (by omega), ite_eq_left ⟨by omega, hq3⟩]
  · rw [rsOut_zT v tanf tb N z d _ (by omega) (Or.inl (by omega)), rsOutIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · rw [rsOut_zT v tanf tb N z d _ (by omega) (Or.inl (by omega)), rsOutIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  · rw [rsOut_zT v tanf tb N z d _ (by omega) (Or.inl (by omega)), rsOutIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
    congr 1; omega
  · rw [rsOut_zT v tanf tb N z d _ (by omega) (Or.inl (by omega)), rsOutIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
    rw [show (v "resBase" + 1 + 3 * k - (v "resBase" + 1)) / 3 = k by omega]
    unfold oldN
    rw [zero_add]

/-- The residue after every round is below `2^ell`. -/
theorem old0_high (d k : Nat) (hk : v "ell" ≤ k) :
    (oldN T (v "w3") (v "i") d 0).testBit k = false := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ :=
    top_all v tanf tb N
  apply Nat.testBit_lt_two_pow
  have hp : 0 < T.pr (v "i") := by
    have := N.rs.p_two; omega
  calc oldN T (v "w3") (v "i") d 0 < T.pr (v "i") := Nat.mod_lt _ hp
    _ ≤ 2 ^ v "ell" := a18
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

/-- The tail's closing branch of the rounds' `ensures` label at a cleared word is the top's
`ensures` label. -/
theorem tpOut_eq (z d q : Nat) (hq : q < v "dim") :
    brX v 0 (rsOut T v (zT v z) d) q = tpOut T v z d q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ :=
    top_all v tanf tb N
  have hAT : allW v + (2 * v "ell" + 2) ≤ topW v := by unfold topW; omega
  have hsep : ∀ a b, a < v "ell" + 1 → b < v "ell" + 1 →
      v "resBase" + 1 + 3 * a ≠ HoareUnloop3TopLowering.base v + v "ell" + 1 + b := by
    intro a b ha hb; omega
  by_cases hd : ∃ k < v "ell" + 1, q = v "resBase" + 1 + 3 * k
  · obtain ⟨k, hk, rfl⟩ := hd
    rw [brX, HoareXReadoutInstrument.branch_data _ _ _ _ _ _ (by decide) hsep k hk, tpOut,
      top_rec_off v tanf tb N _ _ (Or.inl (by omega)), tpOutIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  by_cases hr : ∃ k < v "ell" + 1, q = HoareUnloop3TopLowering.base v + v "ell" + 1 + k
  · obtain ⟨k, hk, rfl⟩ := hr
    rw [brX, HoareXReadoutInstrument.branch_record _ _ _ _ _ _ k hk, Nat.zero_testBit, tpOut,
      top_rec_off v tanf tb N _ _ (Or.inr ⟨by omega, by omega⟩), tpOutIn_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  push Not at hd hr
  rw [brX, HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd hr]
  unfold rsOut tpOut
  apply writeBits_pt
  rw [rsOutIn_ite, tpOutIn_ite, Nat.sub_zero]
  by_cases hs : q = slotA v
  · rw [ite_eq_left hs, ite_eq_left hs]
  rw [ite_eq_right hs, ite_eq_right hs]
  by_cases hres : v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * RWn v ∧
      (q - (v "resBase" + 1)) % 3 = 0
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
    apply old0_high v tanf tb N
    by_contra hlt
    exact hd ((q - (v "resBase" + 1)) / 3) (by omega) (by omega)
  by_cases hlo : q < v "cb"
  · rw [zT_testBit v z q hq,
      ite_eq_right (show ¬ (v "cb" + allW v ≤ q ∧ q < v "cb" + topW v) by omega)]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  by_cases ha : q < v "cb" + allW v
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
  by_cases ht : q < v "cb" + topW v
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
    rw [Nat.testBit_shiftRight, show v "cb" + allW v + (q - (v "cb" + allW v)) = q by omega,
      zT_testBit v z q hq, ite_eq_left ⟨by omega, by omega⟩]
  · simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self]
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      show v "cb" + allW v + (q - (v "cb" + allW v)) = q by omega,
      show v "cb" + topW v + (q - (v "cb" + topW v)) = q by omega, zT_testBit v z q hq,
      ite_eq_right (by omega)]

end meet

#verify_clean tpIn_eq
#verify_clean tail_in
#verify_clean tpOut_eq

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
