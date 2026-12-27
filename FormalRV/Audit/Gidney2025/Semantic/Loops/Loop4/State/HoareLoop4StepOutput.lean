import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4StepComposition
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureRow

/-!
# Final labels and record sums of the fourth step

This module gives the fourth step's final labels and record sums. The three readout bands are deterministic
within a branch; the comparison branch is absent for flag outcome zero. `outLabel` is the final label
(`g16_outLabel`) and `records` the step's records; the `forget_` lemmas compute the marginal of each branch
and of `outputDensity`, and `accOut_modular` shows that the labels compute the modular-addition value in the
source row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepOutput

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.Meaning (forgetRest)
open FormalRV.QParamSpec.Basis (mix)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareLoop4StepComposition (finalBranch conditionalBranch flagBranches outputDensity)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_at bandOverW_off)
open HoareLoop4StepCoherent HoareLoop4StepLowering
open HoareLoop4StepCells (Layout lk relW relWH)
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4Admission (stepSize)

def outLabel (v : String → Nat) (sp : Nat → Bool) (a r m1 m m2 q : Nat) : Bool :=
  if mx1Base v ≤ q ∧ q < nextBase v then m1.testBit (q - mx1Base v)
  else if q = fixSlot v then m.testBit 0
  else if mx2Base v ≤ q ∧ q < relBase v then
    (if m = 0 then false else m2.testBit (q - mx2Base v))
  else lab0 v sp a r q

section Labels
variable (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
  (sp : Nat → Bool) (a r m1 m m2 : Nat) (hm : m < 2)
include h hm

theorem g16_next (q : Nat) (hq : nextBase v ≤ q ∧ q < fixSlot v) :
    g16 v tanf sp a r m1 m m2 q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  rw [g16_off v tanf sp a r h m1 m m2 q hm (fun i hi ↦ by omega),
    g11_off v tanf sp a r h m1 m m2 q hm (fun i hi ↦ by omega) (fun i hi ↦ by omega),
    g7_off v tanf sp a r m1 m q (by rw [flag_eq]; omega) (by omega)]
  unfold g6 HoareConstAddCoherent.labOut HoareConstAddCoherent.labIn
  rw [ite_eq_right (by omega), ite_eq_right (by rw [flagW_eq]; omega), ite_eq_left (by omega)]

theorem g16_outside (q : Nat) (hdim : q < v "dim")
    (hreg : ¬ (v "accBase" ≤ q ∧ q < v "accBase" + 3 * (v "f" + 1)))
    (hfl : q ≠ flag v) (had : ∀ i, i < v "w4" → q ≠ v "addrBase" + i)
    (hr1 : ∀ k, k < v "f" + 1 → q ≠ mx1Base v + k)
    (hfix : q ≠ fixSlot v) (hr2 : ∀ k, k < v "f" + 1 → q ≠ mx2Base v + k)
    (hn : ¬ (nextBase v ≤ q ∧ q < fixSlot v)) :
    g16 v tanf sp a r m1 m m2 q = lab0 v sp a r q := by
  have hfx := (bands v h).2.2.2.1
  have ha0 : ∀ k, k < v "f" + 1 → q ≠ v "accBase" + 3 * k := by intro k hk; omega
  rw [g16_off v tanf sp a r h m1 m m2 q hm had,
    g11_off v tanf sp a r h m1 m m2 q hm ha0 hr2,
    g7_off v tanf sp a r m1 m q hfl hfix,
    g6_off v tanf sp a r h m1 q hdim hreg hfl (by omega),
    g5_off v tanf sp a r m1 q hfl, g4_off v tanf sp a r m1 q ha0 hr1,
    g3_off v tanf sp a r h q (fun k hk ↦ by omega),
    g2_off v tanf sp a r h q ha0, g1_off v sp a r q had]

/-- Every real wire of the final label has the required value, including spectators. -/
theorem g16_outLabel (q : Nat) (hdim : q < v "dim") :
    g16 v tanf sp a r m1 m m2 q = outLabel v sp (accOut v tanf a r) r m1 m m2 q := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  by_cases h1 : mx1Base v ≤ q ∧ q < nextBase v
  · have hk : q - mx1Base v < v "f" + 1 := by omega
    have he : q = mx1Base v + (q - mx1Base v) := by omega
    rw [outLabel, ite_eq_left h1, g16_off v tanf sp a r h m1 m m2 q hm (fun i hi ↦ by omega), he,
      g11_mx1 v tanf sp a r h m1 m m2 _ hm hk]
    simp only [Nat.add_sub_cancel_left]
  by_cases hf : q = fixSlot v
  · subst q
    rw [outLabel, ite_eq_right h1, ite_eq_left rfl,
      g16_off v tanf sp a r h m1 m m2 _ hm (fun i hi ↦ by omega),
      g11_off v tanf sp a r h m1 m m2 _ hm (fun i hi ↦ by omega) (fun i hi ↦ by omega),
      g7_fix]
  by_cases h2 : mx2Base v ≤ q ∧ q < relBase v
  · have hk : q - mx2Base v < v "f" + 1 := by omega
    have he : q = mx2Base v + (q - mx2Base v) := by omega
    rw [outLabel, ite_eq_right h1, ite_eq_right hf, ite_eq_left h2,
      g16_off v tanf sp a r h m1 m m2 q hm (fun i hi ↦ by omega), he,
      g11_mx2 v tanf sp a r h m1 m m2 _ hk]
    simp only [Nat.add_sub_cancel_left]
  rw [outLabel, ite_eq_right h1, ite_eq_right hf, ite_eq_right h2]
  by_cases ha : v "addrBase" ≤ q ∧ q < v "addrBase" + v "w4"
  · obtain ⟨i, hi, rfl⟩ : ∃ i, i < v "w4" ∧ q = v "addrBase" + i :=
      ⟨q - v "addrBase", by omega, by omega⟩
    rw [g16_addr v tanf sp a r h m1 m m2 i hm hi, lab0_addr v sp _ r h i hi]
  have had : ∀ i, i < v "w4" → q ≠ v "addrBase" + i := by intro i hi; omega
  by_cases hreg : v "accBase" ≤ q ∧ q < v "accBase" + 3 * (v "f" + 1)
  · let k := (q - v "accBase") / 3
    have hk : k < v "f" + 1 := by dsimp [k]; omega
    have hmod := Nat.mod_lt (q - v "accBase") (by decide : 0 < 3)
    rcases (show (q - v "accBase") % 3 = 0 ∨ (q - v "accBase") % 3 = 1 ∨
      (q - v "accBase") % 3 = 2 by omega) with hz | hz | hz
    · have he : q = v "accBase" + 3 * k := by dsimp [k]; omega
      rw [g16_off v tanf sp a r h m1 m m2 q hm had, he,
        g11_rail0 v tanf sp a r h m1 m m2 k hk, lab0_rail0 v sp _ r k hk]
    · have he : q = v "accBase" + (3 * k + 1) := by dsimp [k]; omega
      rw [he, g16_rail1 v tanf sp a r h m1 m m2 k hm hk, lab0_rail1 v sp _ r k hk]
    · have he : q = v "accBase" + (3 * k + 2) := by dsimp [k]; omega
      rw [g16_off v tanf sp a r h m1 m m2 q hm had, he,
        g11_off v tanf sp a r h m1 m m2 _ hm (fun j hj ↦ by omega) (fun j hj ↦ by omega),
        g7_rail2 v tanf sp a r h m1 m k hk, lab0_rail2 v sp _ r k (by omega)]
  by_cases hflag : q = flag v
  · subst q
    rw [g16_off v tanf sp a r h m1 m m2 _ hm had,
      g11_off v tanf sp a r h m1 m m2 _ hm
        (fun j hj ↦ by rw [flag_eq]; omega) (fun j hj ↦ by rw [flag_eq]; omega),
      g7_flag v tanf sp a r h m1 m, lab0_flag]
  by_cases hn : nextBase v ≤ q ∧ q < fixSlot v
  · rw [g16_next v h tanf sp a r m1 m m2 hm q hn,
      lab0_rec v sp _ r h q ⟨by omega, by omega⟩]
  rw [g16_outside v h tanf sp a r m1 m m2 hm q hdim hreg hflag had
    (fun j hj ↦ by omega) hf (fun j hj ↦ by omega) hn]
  have hn1 : ¬ onRail (v "accBase") 1 (v "f" + 1) q := by
    unfold onRail
    omega
  simp only [lab0, ite_eq_right hn1]

end Labels

section Forget
variable (v : String → Nat) (h : Layout v)
include h

def records : List Nat := recs (v "cb") (stepSize v)

omit h in
theorem mem_records (q : Nat) : q ∈ records v ↔ v "cb" ≤ q ∧ q < v "cb" + stepSize v := by
  rw [records, mem_recs]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro hq; exact ⟨q - v "cb", by omega, by omega⟩

theorem outLabel_record (sp : Nat → Bool) (a r m1 m m2 q : Nat) (hq : q ∈ records v) :
    outLabel v sp a r m1 m m2 q =
      if mx1Base v ≤ q ∧ q < nextBase v then m1.testBit (q - mx1Base v)
      else if q = fixSlot v then m.testBit 0
      else if mx2Base v ≤ q ∧ q < relBase v then
        (if m = 0 then false else m2.testBit (q - mx2Base v)) else false := by
  unfold outLabel
  rw [lab0_rec v sp a r h q ((mem_records v q).mp hq)]

theorem outLabel_away (sp : Nat → Bool) (a r m1 m m2 q : Nat) (hq : q ∉ records v) :
    outLabel v sp a r m1 m m2 q = lab0 v sp a r q := by
  have hn : ¬ (v "cb" ≤ q ∧ q < v "cb" + stepSize v) :=
    fun hh ↦ hq ((mem_records v q).mpr hh)
  have hg := bands v h
  simp only [outLabel, ite_eq_right (show ¬ (mx1Base v ≤ q ∧ q < nextBase v) by omega),
    ite_eq_right (show q ≠ fixSlot v by omega),
    ite_eq_right (show ¬ (mx2Base v ≤ q ∧ q < relBase v) by omega)]

theorem forget_final_label {ι : Type} (tanf : Nat → Nat) (S : Finset ι) (α : ι → ℂ)
    (sp : ι → Nat → Bool) (a r : ι → Nat) (m1 m m2 : Nat) (hm : m < 2) :
    forgetRest (v "dim") (records v)
        (superOf (v "dim") S α (fun x ↦ g16 v tanf (sp x) (a x) (r x) m1 m m2)) =
      forgetRest (v "dim") (records v)
        (superOf (v "dim") S α (fun x ↦ lab0 v (sp x) (accOut v tanf (a x) (r x)) (r x))) := by
  rw [HoareLoop4StepChannel.superOf_congr_on v S α _ _
    (fun x hx q hq ↦ g16_outLabel v h tanf (sp x) (a x) (r x) m1 m m2 hm q hq)]
  apply HoareQftMeasureRow.forgetRest_superOf_congr
  · intro q hq
    have := (mem_records v q).mp hq
    have := h.band_dim
    omega
  · intro x hx y hy q hq
    rw [outLabel_record v h _ _ _ _ _ _ _ hq, outLabel_record v h _ _ _ _ _ _ _ hq]
  · intro x hx y hy q hq
    rw [lab0_rec v _ _ _ h q ((mem_records v q).mp hq),
      lab0_rec v _ _ _ h q ((mem_records v q).mp hq)]
  · intro x hx q hq
    exact outLabel_away v h _ _ _ _ _ _ q hq

omit h in
theorem forget_mix (base width : Nat) (hb : v "cb" ≤ base)
    (he : base + width ≤ v "cb" + stepSize v) (ρ : DensityMat (v "dim")) :
    forgetRest (v "dim") (records v)
        ((1 / 2 : ℂ) ^ width • mix (v "dim") (recs base width) ρ) =
      forgetRest (v "dim") (records v) ρ := by
  have hc := FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix
    (v "dim") (recs base width) (records v) ?_ ρ
  · simpa only [recs, List.length_map, List.length_range] using! hc
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := (mem_recs _ _ _).mp hq
    exact (mem_records v _).mpr ⟨by omega, by omega⟩

omit h in
theorem forget_sum (n : Nat) (F : Nat → DensityMat (v "dim")) (ρ : DensityMat (v "dim"))
    (hF : ∀ m, m < 2 ^ n → forgetRest (v "dim") (records v) (F m) = ρ) :
    forgetRest (v "dim") (records v)
        ((1 / 2 : ℂ) ^ n • ∑ m ∈ Finset.range (2 ^ n), F m) = ρ := by
  rw [FormalRV.QParamSpec.QParamSpec.Meaning.forgetRest_smul]
  change (1 / 2 : ℂ) ^ n •
    c_eval _ (∑ m ∈ Finset.range (2 ^ n), F m) = ρ
  rw [c_eval_finset_sum]
  change (1 / 2 : ℂ) ^ n •
    (∑ m ∈ Finset.range (2 ^ n), forgetRest (v "dim") (records v) (F m)) = ρ
  rw [Finset.sum_congr rfl (fun m hm ↦ hF m (Finset.mem_range.mp hm))]
  simp only [Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hn : (1 / 2 : ℂ) ^ n * ((2 ^ n : Nat) : ℂ) = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [hn, one_smul]

theorem forget_finalBranch {ι : Type} (tanf : Nat → Nat) (S : Finset ι) (α : ι → ℂ)
    (sp : ι → Nat → Bool) (a r : ι → Nat) (m1 m m2 : Nat) (hm : m < 2) :
    forgetRest (v "dim") (records v) (finalBranch v tanf S α sp a r m1 m m2) =
      forgetRest (v "dim") (records v)
        (superOf (v "dim") S α (fun x ↦ lab0 v (sp x) (accOut v tanf (a x) (r x)) (r x))) := by
  have hg := bands v h
  unfold finalBranch
  rw [forget_mix v _ _ (by omega) (by omega), forget_mix v _ _ (by omega) (by omega)]
  exact forget_final_label v h tanf S α sp a r m1 m m2 hm

theorem forget_conditionalBranch {ι : Type} (tanf : Nat → Nat) (S : Finset ι) (α : ι → ℂ)
    (sp : ι → Nat → Bool) (a r : ι → Nat) (m1 m : Nat) :
    forgetRest (v "dim") (records v) (conditionalBranch v tanf S α sp a r m1 m) =
      forgetRest (v "dim") (records v)
        (superOf (v "dim") S α (fun x ↦ lab0 v (sp x) (accOut v tanf (a x) (r x)) (r x))) := by
  have hg := bands v h
  unfold conditionalBranch
  split
  · exact forget_finalBranch v h tanf S α sp a r m1 0 0 (by decide)
  · rw [forget_mix v _ _ (by omega) (by omega), HoareCompareSweep.records_as_source_band]
    change forgetRest (v "dim") (records v)
      ((1 / 2 : ℂ) ^ (v "f" + 1) • mix (v "dim") (recs (cmpBase v) (v "f" + 1)) _) = _
    rw [forget_mix v _ _ (by omega) (by omega)]
    exact forget_sum v _ _ _ (fun m2 hm2 ↦
      forget_finalBranch v h tanf S α sp a r m1 1 m2 (by decide))

theorem forget_outputDensity {ι : Type} (tanf : Nat → Nat) (S : Finset ι) (α : ι → ℂ)
    (sp : ι → Nat → Bool) (a r : ι → Nat) :
    forgetRest (v "dim") (records v) (outputDensity v tanf S α sp a r) =
      forgetRest (v "dim") (records v)
        (superOf (v "dim") S α (fun x ↦ lab0 v (sp x) (accOut v tanf (a x) (r x)) (r x))) := by
  have hg := bands v h
  unfold outputDensity
  rw [forget_mix v _ _ le_rfl (by omega), forget_mix v _ _ (by omega) (by omega)]
  apply forget_sum
  intro m1 hm1
  unfold flagBranches
  rw [forget_mix v _ _ (by omega) (by omega)]
  simpa only [pow_one] using! forget_sum v 1 _ _
    (fun m hm ↦ forget_conditionalBranch v h tanf S α sp a r m1 m)

end Forget

section Sums
variable (v : String → Nat) (h : Layout v)
include h

theorem outLabel_mx1 (sp : Nat → Bool) (a r m1 m m2 : Nat) :
    outLabel v sp a r m1 m m2 =
      bandOverW (outLabel v sp a r 0 m m2) (fun k ↦ mx1Base v + k) (v "f" + 1) m1 := by
  funext q
  have hg := bands v h
  by_cases hq : mx1Base v ≤ q ∧ q < nextBase v
  · have hk : q - mx1Base v < v "f" + 1 := by omega
    have he : q = mx1Base v + (q - mx1Base v) := by omega
    rw [he, bandOverW_at _ _ _ _ _ hk (fun i j hi hj hh ↦ Nat.add_left_cancel hh)]
    simp only [outLabel, ite_eq_left (show mx1Base v ≤ mx1Base v + (q - mx1Base v) ∧
      mx1Base v + (q - mx1Base v) < nextBase v by omega), Nat.add_sub_cancel_left]
  · rw [bandOverW_off _ _ _ _ q (fun i hi ↦ by omega)]
    simp only [outLabel, ite_eq_right hq]

theorem outLabel_mx2 (sp : Nat → Bool) (a r m1 m2 : Nat) :
    outLabel v sp a r m1 1 m2 =
      bandOverW (outLabel v sp a r m1 1 0) (fun k ↦ mx2Base v + k) (v "f" + 1) m2 := by
  funext q
  have hg := bands v h
  by_cases hq : mx2Base v ≤ q ∧ q < relBase v
  · have hk : q - mx2Base v < v "f" + 1 := by omega
    have he : q = mx2Base v + (q - mx2Base v) := by omega
    rw [he, bandOverW_at _ _ _ _ _ hk (fun i j hi hj hh ↦ Nat.add_left_cancel hh)]
    simp only [outLabel,
      ite_eq_right (show ¬ (mx1Base v ≤ mx2Base v + (q - mx2Base v) ∧
        mx2Base v + (q - mx2Base v) < nextBase v) by omega),
      ite_eq_right (show mx2Base v + (q - mx2Base v) ≠ fixSlot v by omega),
      ite_eq_left (show mx2Base v ≤ mx2Base v + (q - mx2Base v) ∧
        mx2Base v + (q - mx2Base v) < relBase v by omega),
      Nat.one_ne_zero, ite_false, Nat.add_sub_cancel_left]
  · rw [bandOverW_off _ _ _ _ q (fun i hi ↦ by omega)]
    simp only [outLabel, ite_eq_right hq]

theorem sum_mx1 {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (sp : ι → Nat → Bool) (a r : ι → Nat) (m m2 : Nat) :
    (∑ m1 ∈ Finset.range (2 ^ (v "f" + 1)),
      superOf (v "dim") S α (fun x ↦ outLabel v (sp x) (a x) (r x) m1 m m2)) =
      mix (v "dim") (recs (mx1Base v) (v "f" + 1))
        (superOf (v "dim") S α (fun x ↦ outLabel v (sp x) (a x) (r x) 0 m m2)) := by
  have hg := bands v h
  have hd := h.band_dim
  conv_lhs =>
    arg 2
    ext m1
    rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _
      (fun x hx ↦ outLabel_mx1 v h (sp x) (a x) (r x) m1 m m2)]
  apply HoareLoop1Coherent.sum_branch_mix
  · intro k hk; omega
  · intro i j hi hj hh; exact Nat.add_left_cancel hh
  · intro x hx k hk
    simp only [outLabel, ite_eq_left (show mx1Base v ≤ mx1Base v + k ∧
      mx1Base v + k < nextBase v by omega), Nat.zero_testBit]

theorem sum_mx2 {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (sp : ι → Nat → Bool) (a r : ι → Nat) (m1 : Nat) :
    (∑ m2 ∈ Finset.range (2 ^ (v "f" + 1)),
      superOf (v "dim") S α (fun x ↦ outLabel v (sp x) (a x) (r x) m1 1 m2)) =
      mix (v "dim") (recs (mx2Base v) (v "f" + 1))
        (superOf (v "dim") S α (fun x ↦ outLabel v (sp x) (a x) (r x) m1 1 0)) := by
  have hg := bands v h
  have hd := h.band_dim
  conv_lhs =>
    arg 2
    ext m2
    rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _
      (fun x hx ↦ outLabel_mx2 v h (sp x) (a x) (r x) m1 m2)]
  apply HoareLoop1Coherent.sum_branch_mix
  · intro k hk; omega
  · intro i j hi hj hh; exact Nat.add_left_cancel hh
  · intro x hx k hk
    simp only [outLabel, ite_eq_right (show ¬ (mx1Base v ≤ mx2Base v + k ∧
        mx2Base v + k < nextBase v) by omega),
      ite_eq_right (show mx2Base v + k ≠ fixSlot v by omega),
      ite_eq_left (show mx2Base v ≤ mx2Base v + k ∧ mx2Base v + k < relBase v by omega),
      Nat.one_ne_zero, ite_false, Nat.zero_testBit]

end Sums

/-- The value computed by the labels is the modular-addition value in the source row. -/
theorem accOut_modular (v : String → Nat) (h : Layout v) (tanf : Nat → Nat) (a r x : Nat)
    (ha : a < v "trunc") (hx : x < v "trunc")
    (hfirst : t1 v tanf r = HoareLoop4StepCells.encoded v x) :
    accOut v tanf a r = (a + x) % v "trunc" := by
  rw [accOut_eq_result, bsum, hfirst, HoareLoop4StepCells.encoded_eq_sub v h x hx]
  exact HoareModAddBackChain.result_encoded_subtraction_mod (v "f") (v "trunc") a x
    h.trunc_le ha hx


#verify_clean g16_next
#verify_clean g16_outside
#verify_clean g16_outLabel
#verify_clean forget_final_label
#verify_clean forget_outputDensity
#verify_clean sum_mx1
#verify_clean sum_mx2
#verify_clean accOut_modular

end FormalRV.Audit.Gidney2025.HoareLoop4StepOutput
