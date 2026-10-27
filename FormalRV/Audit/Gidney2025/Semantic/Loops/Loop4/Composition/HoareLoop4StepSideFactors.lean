import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepFamilySum

/-!
# Fourth-loop step: side label facts and the statement-15 coefficient

This module gives the label facts of the fourth-loop step's lookup, subtraction and add-back on the input
family, and the statement-15 coefficient, which under the two table laws is the reading weight alone
(`c15L_family`, with `readW` the reading weight). `carry_wrap_sign` shows that the comparator's carry sign is
the add-back readout's wrap sign, and `side_factors` gives one side's reading factors.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4StepChannel (ventSign VentLaw)
open HoareUnloop3StepCells (sign_eq_prod sign_mul_self cifKappa_records ppUpto_congr
  sign_congr sign_xor sign_zero bits_of_words sign_word_xor addAct_congr
  forgetRest_outerOf_congr forgetRest_outerOf_zero branch_congr recordProj
  forgetLin cascade_congr)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The first table's word at an address. -/
noncomputable def anf1 (v : String → Nat) (aenv : ArrEnv) (addr : Nat) : Nat :=
  AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4") (v "f" + 1) (v "tOff") addr
    (2 ^ (v "w4"))

/-- A label's accumulator word on rail 1. -/
def accW (v : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun k ↦ f (v "accBase" + (3 * k + 1))) (v "f" + 1)

/-- A label's address word. -/
def addrW (v : String → Nat) (f : Nat → Bool) : Nat := ewWord (v "addrBase") (v "w4") f

/-- A word read back from its own low bits. -/
theorem bitWord_testBit_mod (n w : Nat) : bitWord (fun k ↦ n.testBit k) w = n % 2 ^ w := by
  apply (bitWord_eq_iff _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
  intro j hj
  rw [Nat.testBit_mod_two_pow]
  simp [hj]

/-- The readout sign of the zero word. -/
theorem sign_word_zero (W m : Nat) : ReadoutGraphFamily.sign W m 0 = 1 := by
  rw [sign_eq_prod]
  exact Finset.prod_eq_one (fun k _ ↦ by simp)

section labels
variable (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (f : Nat → Bool)
  (hpp : ∀ k < 2 ^ (v "w4"), f (v "ppBase" + k) = false)
  (hrec : ∀ k < lk v, f (v "cb" + k) = false)
  (h0 : ∀ k < v "f" + 1, f (v "accBase" + 3 * k) = false)
  (hcar : ∀ k < v "f" + 1, f (v "accBase" + (3 * k + 2)) = false)
include h hpp hrec hcar

/-- The first lookup and the subtraction keep every wire off the helper and product band. -/
theorem lsLabel_keep (q : Nat) (hq : q < v "dim")
    (hlo : q < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ q)
    (hhelp : v "accBase" + 3 * (v "f" + 1) ≤ q) : lsLabel v aenv f q = f q := by
  let lv := HoareLoop4LookupContract.values v
  have hh := (acc_addr v h); have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.f1
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hcb : v "ppBase" + 2 ^ (v "w4") ≤ v "cb" := hpt.trans hct
  have hfit : v "cb" + lk v ≤ v "dim" := by
    have hf := recSub_fit v h (recordBase v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    simp only at hf
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
    have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
    have hq3 := Nat.two_pow_pos (v "w4")
    have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
      have := h.half_pow; unfold relW; omega
    omega
  have hl := HoareLoop4LookupContract.lookup_layout v h.guard
  have keepLk (w : Nat) (hw : w < v "dim")
      (hwp : w < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ w)
      (hwr : ∀ j < v "f" + 1, w ≠ v "accBase" + 3 * j) :
      HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
        (HoareLookupConsume.canonical lv f) w = f w :=
    HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec w hw
      (by change w < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ w; omega)
      (fun j hj ↦ by change j < v "f" + 1 at hj; change w ≠ v "accBase" + 3 * j; exact hwr j hj)
  have hc : ∀ j, j ≤ v "f" - 1 + 1 → HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
      (HoareLookupConsume.canonical lv f) (v "accBase" + 3 * j + 2) = false := fun j hj ↦ by
    rw [keepLk _ (by omega) (Or.inl (by omega)) (fun i hi ↦ by omega)]
    simpa only [Nat.add_assoc] using hcar j (by omega)
  unfold lsLabel
  rw [final_rest _ _ _ hc q (fun j hj ↦ by omega)]
  exact keepLk q hq hlo (fun j hj ↦ by omega)

include h0 in
/-- The first lookup and the subtraction leave the table word plus the accumulator on rail 1. -/
theorem lsLabel_rail1 (j : Nat) (hj : j < v "f" + 1) :
    lsLabel v aenv f (v "accBase" + (3 * j + 1)) =
      (anf1 v aenv (addrW v f) + accW v f).testBit j := by
  let lv := HoareLoop4LookupContract.values v
  let Lk := HoareLookupConsume.familyLabel false lv (arrAt aenv "Tanf")
    (HoareLookupConsume.canonical lv f)
  have hh := (acc_addr v h); have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.f1
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hcb : v "ppBase" + 2 ^ (v "w4") ≤ v "cb" := hpt.trans hct
  have hfit : v "cb" + lk v ≤ v "dim" := by
    have hf := recSub_fit v h (recordBase v, false)
      ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, by simp⟩)
    simp only at hf
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
    have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
    have hq3 := Nat.two_pow_pos (v "w4")
    have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
      have := h.half_pow; unfold relW; omega
    omega
  have hl := HoareLoop4LookupContract.lookup_layout v h.guard
  have keepLk (w : Nat) (hw : w < v "dim") (hwp : w < v "ppBase")
      (hwr : ∀ j < v "f" + 1, w ≠ v "accBase" + 3 * j) : Lk w = f w :=
    HoareLookupConsume.canonical_output_off lv hl (arrAt aenv "Tanf") f hpp hrec w hw
      (by change w < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ w; omega)
      (fun j hj ↦ by change j < v "f" + 1 at hj; change w ≠ v "accBase" + 3 * j; exact hwr j hj)
  have hc : ∀ i, i ≤ v "f" - 1 + 1 → Lk (v "accBase" + 3 * i + 2) = false := fun i hi ↦ by
    rw [keepLk _ (by omega) (by omega) (fun k hk ↦ by omega)]
    simpa only [Nat.add_assoc] using hcar i (by omega)
  have ha0 : ∀ i, i ≤ v "f" - 1 + 1 →
      Lk (v "accBase" + 3 * i) = (anf1 v aenv (addrW v f)).testBit i := by
    intro i hi
    have e : Lk (v "accBase" + 3 * i) =
        (xorNN (v "f" + 1) (bitWord (fun t ↦ f (v "accBase" + 3 * t)) (v "f" + 1))
          (anf1 v aenv (addrW v f))).testBit i :=
      HoareLookupWriters.label_position lv hl _ _ _ i (by change i < v "f" + 1; omega)
    rw [e, testBit_xorNN _ _ _ _ (by omega), testBit_bitWord _ _ _ (by omega), h0 i (by omega),
      Bool.false_xor]
  have hb : ∀ i, i ≤ v "f" - 1 + 1 →
      Lk (v "accBase" + 3 * i + 1) = (accW v f).testBit i := by
    intro i hi
    rw [keepLk _ (by omega) (by omega) (fun k hk ↦ by omega)]
    unfold accW
    rw [testBit_bitWord _ _ _ (by omega)]
    simp only [Nat.add_assoc]
  unfold lsLabel
  rw [show v "accBase" + (3 * j + 1) = v "accBase" + 3 * j + 1 by omega]
  exact final_target_sum _ _ _ hc _ _ ha0 hb j (by omega)

include h0 in
theorem lsLabel_accW :
    accW v (lsLabel v aenv f) = (anf1 v aenv (addrW v f) + accW v f) % 2 ^ (v "f" + 1) := by
  apply (bitWord_eq_iff _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
  intro j hj
  rw [lsLabel_rail1 v h aenv f hpp hrec h0 hcar j hj, Nat.testBit_mod_two_pow]
  simp [hj]

theorem lsLabel_addrW : addrW v (lsLabel v aenv f) = addrW v f := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  apply bitWord_congr
  intro t ht
  exact lsLabel_keep v h aenv f hpp hrec hcar _ (by omega) (Or.inl (by omega)) (by omega)

end labels

/-- The add-back label after the flag readout keeps the reading on the fixup record, rail 0
clear, the add-back result on rail 1 and the address. -/
theorem s14LabelL_facts (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "f" + 1)))
    (m : Fin (2 ^ 1)) (u : Nat → Bool) :
    s14LabelL v r m u (fixSlot v) = m.val.testBit 0 ∧
      (∀ k < v "f" + 1, s14LabelL v r m u (v "accBase" + 3 * k) = false) ∧
      (∀ k < v "f" + 1, s14LabelL v r m u (v "accBase" + (3 * k + 1)) =
        (result (v "f") (v "trunc") (accW v u)).testBit k) ∧
      addrW v (s14LabelL v r m u) = addrW v u := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  refine ⟨(addback_flag_cells v h u r.val _ m.val).1, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · have e := addback_helper v h u r.val (result (v "f") (v "trunc") (accW v u)) m.val k 0 hk
      (by decide)
    simp only [Nat.add_zero, if_neg (show (0 : Nat) ≠ 1 by decide)] at e
    exact e
  · have e := addback_helper v h u r.val (result (v "f") (v "trunc") (accW v u)) m.val k 1 hk
      (by decide)
    rw [if_pos (rfl : (1 : Nat) = 1)] at e
    exact e
  · apply bitWord_congr
    intro t ht
    show s14LabelL v r m u (v "addrBase" + t) = u (v "addrBase" + t)
    exact addback_readout_off v h u r.val _ m.val _ (by omega) (Or.inr (by omega))
      (Or.inl (by omega))

/-- The comparator's carry phase on the second lookup's output of an add-back label reads the
add-back result against the second table's word. -/
theorem carry_on_side (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) (u : Nat → Bool)
    (hu : Meets (postCells v) (s14LabelL v r m u))
    (ht2 : table2 v aenv (addrW v u) < 2 ^ (v "f" + 1)) :
    HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
        (out2 v aenv (s14LabelL v r m u)) =
      HoareCompareSweep.comparisonPhase (v "f" + 1) (table2 v aenv (addrW v u))
        (result (v "f") (v "trunc") (accW v u)) := by
  let lv := HoareLoop4ComparisonLookup.values v
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hl := HoareLoop4ComparisonLookup.lookup_layout v h.guard
  obtain ⟨_, hr0, hr1, hadr⟩ := s14LabelL_facts v h r m u
  have hres : result (v "f") (v "trunc") (accW v u) < 2 ^ (v "f" + 1) := by
    unfold result
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have w1 : bitWord (fun k ↦ out2 v aenv (s14LabelL v r m u) (v "accBase" + (3 * k + 1)))
      (v "f" + 1) = result (v "f") (v "trunc") (accW v u) := by
    apply (bitWord_eq_iff _ _ _ hres).mpr
    intro k hk
    rw [out2_off v h aenv _ hu (v "accBase" + (3 * k + 1)) (by omega) (Or.inr (by omega))
      (fun j hj ↦ by omega), hr1 k hk]
  have w0 : bitWord (fun k ↦ out2 v aenv (s14LabelL v r m u) (v "accBase" + 3 * k))
      (v "f" + 1) = table2 v aenv (addrW v u) := by
    apply (bitWord_eq_iff _ _ _ ht2).mpr
    intro k hk
    have e : out2 v aenv (s14LabelL v r m u) (v "accBase" + 3 * k) =
        (xorNN (v "f" + 1)
          (bitWord (fun j ↦ s14LabelL v r m u (v "accBase" + 3 * j)) (v "f" + 1))
          (table2 v aenv (addrW v (s14LabelL v r m u)))).testBit k :=
      HoareLookupWriters.label_position lv hl _ _ _ k hk
    rw [e, testBit_xorNN _ _ _ _ hk, testBit_bitWord _ _ _ hk, hr0 k hk, Bool.false_xor, hadr]
  unfold HoareCompareConsume.carryPhase
  rw [w1, w0]

#verify_clean bitWord_testBit_mod
#verify_clean sign_word_zero
#verify_clean lsLabel_keep
#verify_clean lsLabel_rail1
#verify_clean lsLabel_accW
#verify_clean lsLabel_addrW
#verify_clean s14LabelL_facts
#verify_clean carry_on_side

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareModAddBackChain (wrap result)
open HoareUnloop3StepCells (sign_eq_prod)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The comparison against the second table word `2^(bits+1) - (p - s)` reads the add-back's
borrow: its carry sign is the add-back readout's wrap sign. -/
theorem carry_wrap_sign (bits p a s : Nat) (hp : p ≤ 2 ^ bits) (ha : a < p) (hs : s < p) :
    let b := (a + (2 ^ (bits + 1) - s) % 2 ^ (bits + 1)) % 2 ^ (bits + 1)
    HoareCompareSweep.comparisonPhase (bits + 1) (2 ^ (bits + 1) - (p - s))
        (HoareModAddBackChain.result bits p b) =
      (-1 : ℂ) ^ HoareModAddBackChain.wrap bits b := by
  dsimp only
  obtain ⟨hw, ho⟩ := HoareLoop4StepChannel.encoded_correction bits p a s hp ha hs
  have hn : 2 ^ (bits + 1) = 2 * 2 ^ bits := by rw [pow_succ]; omega
  have hw' : HoareModAddBackChain.wrap bits
      ((a + (2 ^ (bits + 1) - s) % 2 ^ (bits + 1)) % 2 ^ (bits + 1)) =
      if a < s then 1 else 0 := by
    unfold HoareModAddBackChain.wrap
    rw [hw]
    by_cases has : a < s <;> simp [has]
  rw [ho, hw']
  unfold HoareCompareSweep.comparisonPhase
  by_cases has : a < s
  · have hc : 2 ^ (bits + 1) ≤ 2 ^ (bits + 1) - (p - s) + (a + p - s) := by omega
    rw [if_pos has, if_pos has, if_pos hc, pow_one]
  · have hc : ¬ 2 ^ (bits + 1) ≤ 2 ^ (bits + 1) - (p - s) + (a - s) := by omega
    rw [if_neg has, if_neg has, if_neg hc, pow_zero]

/-- The reading weight of a statement-15 reading: the selected reading needs the flag reading
one, the unselected reading needs it zero. -/
noncomputable def readW (v : String → Nat) (q : R15 v) : ℂ :=
  Sum.elim
    (fun z : Fin (2 ^ (v "f" + 1)) × R14 v ↦
      if z.2.2.val.testBit 0 = true then
        (1 / 2 : ℂ) ^ (v "f" + 1) * (1 / 2) * (1 / 2) ^ (v "f" + 1) else 0)
    (fun z : R14 v ↦
      if z.2.val.testBit 0 = false then (1 / 2 : ℂ) ^ (v "f" + 1) * (1 / 2) else 0) q

/-- The input's wrap bit: whether the accumulator is below the subtracted table value. -/
def wIn (v : String → Nat) (sTab : Nat → Nat) (f : Nat → Bool) : Nat :=
  if accW v f < sTab (addrW v f) then 1 else 0

section side
variable (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (sTab : Nat → Nat)
  (hfirst : ∀ addr < 2 ^ v "w4",
    anf1 v aenv addr = (2 ^ (v "f" + 1) - sTab addr) % 2 ^ (v "f" + 1))
  (hsecond : ∀ addr < 2 ^ v "w4",
    table2 v aenv addr = 2 ^ (v "f" + 1) - (v "trunc" - sTab addr))
  (hmod : v "trunc" ≤ 2 ^ v "f") (hs : ∀ addr < 2 ^ v "w4", sTab addr < v "trunc")
  (f : Nat → Bool)
  (hpp : ∀ k < 2 ^ v "w4", f (v "ppBase" + k) = false)
  (hrec : ∀ k < lk v, f (v "cb" + k) = false)
  (hin : mxSubInput v (fun _ ↦ 0) f)
  (hcl : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v, f p.1 = p.2)
  (hacc : accW v f < v "trunc")
include h hfirst hsecond hmod hs hpp hrec hin hcl hacc

/-- One side's reading factors on the input family, under the two table laws. -/
theorem side_factors (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) :
    let L := lsLabel v aenv f
    s14LabelL v r m L (fixSlot v) = m.val.testBit 0 ∧
      kL v (fun _ ↦ 0) r m L = (-1 : ℂ) ^ (m.val * wIn v sTab f) ∧
      HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
          (out2 v aenv (s14LabelL v r m L)) = (-1 : ℂ) ^ wIn v sTab f := by
  intro L
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have h0 : ∀ k < v "f" + 1, f (v "accBase" + 3 * k) = false := fun k hk ↦ by
    simpa using hin.2.2.2 k hk
  have hcar : ∀ k < v "f" + 1, f (v "accBase" + (3 * k + 2)) = false := hin.1
  have hmeet : Meets (extCells v) L := lsLabel_meets v h aenv (fun _ ↦ 0) f hpp hrec hin hcl
  have haddr : addrW v L = addrW v f := lsLabel_addrW v h aenv f hpp hrec hcar
  have hA : addrW v f < 2 ^ v "w4" := bitWord_lt _ _
  have hS := hs _ hA
  have hacc' : accW v L = (accW v f + (2 ^ (v "f" + 1) - sTab (addrW v f)) %
      2 ^ (v "f" + 1)) % 2 ^ (v "f" + 1) := by
    rw [lsLabel_accW v h aenv f hpp hrec h0 hcar, hfirst _ hA, Nat.add_comm]
  obtain ⟨hw, _⟩ := HoareLoop4StepChannel.encoded_correction (v "f") (v "trunc")
    (accW v f) (sTab (addrW v f)) hmod hacc hS
  have hwrap : wrap (v "f") (accW v L) = wIn v sTab f := by
    rw [hacc']
    unfold wrap wIn
    rw [hw]
    by_cases hlt : accW v f < sTab (addrW v f) <;> simp [hlt]
  obtain ⟨hflag, _, _, _⟩ := s14LabelL_facts v h r m L
  refine ⟨hflag, ?_, ?_⟩
  · unfold kL
    simp only [sign_word_zero, one_mul]
    change (-1 : ℂ) ^ (m.val * wrap (v "f") (accW v L)) = _
    rw [hwrap]
  · have ht2 : table2 v aenv (addrW v L) < 2 ^ (v "f" + 1) := by
      rw [haddr, hsecond _ hA]
      have := Nat.two_pow_pos (v "f" + 1)
      omega
    rw [carry_on_side v h aenv r m L (s14_transfer v h r m L hmeet) ht2, haddr,
      hsecond _ hA, ← hwrap, hacc']
    exact carry_wrap_sign (v "f") (v "trunc") (accW v f) (sTab (addrW v f)) hmod hacc hS

end side

theorem wIn_cases (v : String → Nat) (sTab : Nat → Nat) (f : Nat → Bool) :
    wIn v sTab f = 0 ∨ wIn v sTab f = 1 := by
  unfold wIn
  split_ifs <;> simp

/-- Statement 15's vented coefficient on the input family is the reading weight alone: under
the two table laws the comparator's carry phase cancels the add-back readout's wrap phase. -/
theorem c15L_family (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (sTab : Nat → Nat)
    (hfirst : ∀ addr < 2 ^ v "w4",
      anf1 v aenv addr = (2 ^ (v "f" + 1) - sTab addr) % 2 ^ (v "f" + 1))
    (hsecond : ∀ addr < 2 ^ v "w4",
      table2 v aenv addr = 2 ^ (v "f" + 1) - (v "trunc" - sTab addr))
    (hmod : v "trunc" ≤ 2 ^ v "f") (hs : ∀ addr < 2 ^ v "w4", sTab addr < v "trunc")
    (q : R15 v) (f g : Nat → Bool)
    (hppf : ∀ k < 2 ^ v "w4", f (v "ppBase" + k) = false)
    (hrecf : ∀ k < lk v, f (v "cb" + k) = false)
    (hinf : mxSubInput v (fun _ ↦ 0) f)
    (hclf : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v, f p.1 = p.2)
    (haccf : accW v f < v "trunc")
    (hppg : ∀ k < 2 ^ v "w4", g (v "ppBase" + k) = false)
    (hrecg : ∀ k < lk v, g (v "cb" + k) = false)
    (hing : mxSubInput v (fun _ ↦ 0) g)
    (hclg : ∀ p ∈ carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v, g p.1 = p.2)
    (haccg : accW v g < v "trunc") :
    c15L v aenv (fun _ ↦ 0) q (lsLabel v aenv f) (lsLabel v aenv g) = readW v q := by
  have sf := side_factors v h aenv sTab hfirst hsecond hmod hs f hppf hrecf hinf hclf haccf
  have sg := side_factors v h aenv sTab hfirst hsecond hmod hs g hppg hrecg hing hclg haccg
  rcases wIn_cases v sTab f with wf | wf <;> rcases wIn_cases v sTab g with wg | wg
  all_goals
    rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩
    all_goals
      obtain ⟨f2, f3, f4⟩ := sf r m
      obtain ⟨g2, g3, g4⟩ := sg r m
      simp only [c15L, c14L, readW, Sum.elim_inl, Sum.elim_inr, f2, f3, f4, g2, g3, g4,
        wf, wg]
      rcases m with ⟨_ | _ | mv, hmv⟩
      rotate_left 2
      · exfalso
        simp at hmv
      all_goals simp <;> ring

#verify_clean carry_wrap_sign
#verify_clean side_factors
#verify_clean wIn_cases
#verify_clean c15L_family

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
