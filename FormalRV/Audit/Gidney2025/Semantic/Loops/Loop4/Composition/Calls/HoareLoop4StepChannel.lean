import FormalRV.QParamSpec.Hoare.PairRange
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareUnlookPhaseupCoh

/-!
# Statement channels of the fourth step on coherent families

This module gives the fourth step's statement channels on finite coherent families. These are semantic helpers
for the parsed lowering, independent of the step's spec row: `copy_step`, `flag_copy_step` and
`flag_readout_step` are the channels, `VentLaw` and `ventSign` the vent's table law and sign, and
`first_vent_cancel`, `second_vent_cancel` and `flag_compare_cancel` the sign cancellations.

The conditional comparison has a branch-dependent record mixture: on flag outcome zero its records remain
clean. The final composition must retain that distinction until records are forgotten. A whole-step row and
consumption of its callee rows are separate obligations.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepChannel

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.BasisTransport FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.Basis (mix)
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout lk relW relWH)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4Admission (stepSize)
open HoareAddNoCarryCoherent (recs addNoCarry_superposition)
open HoareXReadoutInstrument (branch phase chain_family)
open HoareLoop1Coherent (cif_phase_superOf)
open FormalRV.Audit.GidneyEkera2021.HoareUnlookPhaseupCoh
  (phaseExponent masked_phase_pair)

section Statements
variable {ι : Type} (v : String → Nat) (h : Layout v)
  (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)

include h

theorem copy_step (F : ι → Nat → Bool) :
    c_eval (copyCmd v) (superOf (v "dim") S α F) =
      superOf (v "dim") S α
        (fun x ↦ cascActS (copyBase v) 3 (v "addrBase") 1 (v "w4") (F x)) := by
  exact HoareCascadeConsume.row_on_superposition 0 {} (HoareLoop4Window.values v)
    (HoareLoop4Window.geometry v h.guard) S α F _
    (HoareCascadeContract.block 0 {} (HoareLoop4Window.values v))


theorem flag_copy_step (tanf : Nat → Nat) (m1 : Nat) :
    c_eval (cxFCmd v)
        (superOf (v "dim") S α (fun x ↦ g4 v tanf (sp x) (a x) (r x) m1)) =
      superOf (v "dim") S α (fun x ↦ g5 v tanf (sp x) (a x) (r x) m1) := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hwt : FormalRV.Arithmetic.Gate.WellTyped (v "dim")
      (.CX (v "accBase" + (3 * v "f" + 1)) (flag v)) := by
    simp only [FormalRV.Arithmetic.Gate.WellTyped, flag_eq]
    omega
  let G : FormalRV.Framework.Gate := .CX (v "accBase" + (3 * v "f" + 1)) (flag v)
  change c_eval (gateCom (v "dim") G)
    (superOf (v "dim") S α (fun x ↦ g4 v tanf (sp x) (a x) (r x) m1)) =
    superOf (v "dim") S α
      (fun x ↦ FormalRV.Arithmetic.Gate.applyNat G (g4 v tanf (sp x) (a x) (r x) m1))
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_map _ S α _ _ (FormalRV.Arithmetic.Gate.applyNat G)
    (fun _ _ _ _ ↦ IsPairChannel.gateCom _ G hwt _ _)

omit h in
/-- Equality of labels on real wires is enough; out-of-range spectator bits are irrelevant. -/
theorem superOf_congr_on (F G : ι → Nat → Bool)
    (he : ∀ x ∈ S, ∀ q, q < v "dim" → F x q = G x q) :
    superOf (v "dim") S α F = superOf (v "dim") S α G := by
  unfold superOf outerOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [f_to_vec_congr _ _ _ (he x hx), f_to_vec_congr _ _ _ (he y hy)]


theorem flag_readout_step (tanf : Nat → Nat) (m1 : Nat) :
    c_eval (.useq (hCmd v) (.useq (measCmd v) (fixCmd v)))
        (superOf (v "dim") S α (fun x ↦ g6 v tanf (sp x) (a x) (r x) m1)) =
      (1 / 2 : ℂ) • ∑ m ∈ Finset.range 2,
        superOf (v "dim") S
          (fun x ↦ α x * phase (flag v) 1 1 m (g6 v tanf (sp x) (a x) (r x) m1))
          (fun x ↦ g7 v tanf (sp x) (a x) (r x) m1 m) := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hfix := fix_in_band v h
  have hc := chain_family (v "dim") 1 (flag v) 1 (fixSlot v) (by decide)
    (by intro k hk; rw [flag_eq]; omega) (by omega)
    (by intro j k hj hk; have := flag_fix_sep v h; omega) S α
    (fun x ↦ g6 v tanf (sp x) (a x) (r x) m1)
    (by intro x hx k hk; have hk0 : k = 0 := by omega
        subst k; simpa using! g6_fix v tanf (sp x) (a x) (r x) h m1)
  simpa [HoareReadoutContracts.mxChain, HoareReadoutContracts.mxCell,
    hCmd, measCmd, fixCmd, g7] using! hc


end Statements

section Phases

open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto ppProd_eq)
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking (ppUpto_split)
open TableLoop (tblAcc_eq_anfFold_bit)
open SubmaskPP (subProd_eq_ppProd)

/-- Bit-sliced ANF storage, at one of the two actual cube offsets. -/
def VentLaw (v : String → Nat) (tanf tb : Nat → Nat) (cube : Nat) : Prop :=
  ∀ b, b < v "f" + 1 → ∀ lo, lo < 2 ^ half v → ∀ hi, hi < 2 ^ rest v →
    (tb (cube * 4096 + b * 2 ^ half v + lo)).testBit hi =
      (tanf (cube + lo + 2 ^ half v * hi)).testBit b

noncomputable def ventSign (v : String → Nat) (tb : Nat → Nat) (base b : Nat)
    (f : Nat → Bool) : ℂ :=
  (-1 : ℂ) ^ phaseExponent
    (fun lo hi ↦ (tb (base + b * 2 ^ half v + lo)).testBit hi)
    (v "ppBase") (v "ppBase" + 2 ^ half v) (2 ^ half v) (2 ^ rest v) f

theorem prod_packed (L H : Nat) (hL : 0 < L) (f : Nat → ℂ) :
    (∏ lo ∈ Finset.range L, ∏ hi ∈ Finset.range H, f (lo + L * hi)) =
      ∏ s ∈ Finset.range (L * H), f s := by
  classical
  rw [← Finset.prod_product (Finset.range L) (Finset.range H)
    (fun p : Nat × Nat ↦ f (p.1 + L * p.2))]
  refine Finset.prod_bij (fun p _ ↦ p.1 + L * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨hl, hh⟩ := Finset.mem_product.mp hp
    have hl := Finset.mem_range.mp hl
    have hh := Finset.mem_range.mp hh
    apply Finset.mem_range.mpr
    nlinarith
  · intro p hp q hq he
    have hp := Finset.mem_product.mp hp
    have hq := Finset.mem_product.mp hq
    have hpl := Finset.mem_range.mp hp.1
    have hql := Finset.mem_range.mp hq.1
    have hm := congrArg (fun n ↦ n % L) he
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero,
      Nat.mod_eq_of_lt hpl, Nat.mod_eq_of_lt hql] at hm
    apply Prod.ext hm
    nlinarith
  · intro s hs
    refine ⟨(s % L, s / L), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt s hL), Finset.mem_range.mpr ?_⟩, Nat.mod_add_div s L⟩
    exact (Nat.div_lt_iff_lt_mul hL).mpr (by simpa [Nat.mul_comm] using! Finset.mem_range.mp hs)

/-- The grid sign is the lookup bit's sign, with the table law as an explicit hypothesis. -/
theorem ventSign_eq (v : String → Nat) (h : Layout v) (tanf tb : Nat → Nat) (cube b ad : Nat)
    (hb : b < v "f" + 1) (hlaw : VentLaw v tanf tb cube) (f : Nat → Bool)
    (hl : ∀ lo, lo < 2 ^ half v → f (v "ppBase" + lo) = ppUpto ad lo (half v))
    (hh : ∀ hi, hi < 2 ^ rest v → f (v "ppBase" + 2 ^ half v + hi) =
      ppUpto (ad / 2 ^ half v) hi (rest v)) :
    ventSign v tb (cube * 4096) b f =
      if (AnfFold.anfFoldN tanf (v "w4") (v "f" + 1) cube ad (2 ^ v "w4")).testBit b
      then -1 else 1 := by
  have hsel : ∀ s, SubmaskPP.subProd ad s (v "w4") =
      if ppUpto ad s (v "w4") then 1 else 0 := by
    intro s
    rw [subProd_eq_ppProd, ppProd_eq]
  rw [← tblAcc_eq_anfFold_bit tanf (v "w4") (v "f" + 1) cube ad _ hsel b hb,
    ← HoareLoop1Coherent.prod_sign tanf cube b]
  unfold ventSign phaseExponent
  simp only [← Finset.prod_pow_eq_pow_sum]
  have he : (∏ lo ∈ Finset.range (2 ^ half v), ∏ hi ∈ Finset.range (2 ^ rest v),
      (-1 : ℂ) ^ (if (tb (cube * 4096 + b * 2 ^ half v + lo)).testBit hi &&
        f (v "ppBase" + lo) && f (v "ppBase" + 2 ^ half v + hi) then 1 else 0)) =
      ∏ lo ∈ Finset.range (2 ^ half v), ∏ hi ∈ Finset.range (2 ^ rest v),
        if (tanf (cube + (lo + 2 ^ half v * hi))).testBit b then
          (if ppUpto ad (lo + 2 ^ half v * hi) (v "w4") then (-1 : ℂ) else 1) else 1 := by
    refine Finset.prod_congr rfl (fun lo hlo ↦ Finset.prod_congr rfl (fun hi hhi ↦ ?_))
    have hlo := Finset.mem_range.mp hlo
    have hhi := Finset.mem_range.mp hhi
    rw [hlaw b hb lo hlo hi hhi, hl lo hlo, hh hi hhi, ← h.halves,
      ppUpto_split ad lo hi (half v) (rest v) hlo]
    simp only [Nat.add_assoc]
    cases (tanf (cube + (lo + 2 ^ half v * hi))).testBit b <;>
      cases ppUpto ad lo (half v) <;> cases ppUpto (ad / 2 ^ half v) hi (rest v) <;> simp
  rw [he, prod_packed _ _ (Nat.two_pow_pos _)
    (fun s ↦ if (tanf (cube + s)).testBit b then
      (if ppUpto ad s (v "w4") then (-1 : ℂ) else 1) else 1), h.prod]


theorem first_vent_cancel (v : String → Nat) (h : Layout v) (tanf tb : Nat → Nat)
    (hlaw : VentLaw v tanf tb (v "tOff")) (sp : Nat → Bool) (a r m1 m m2 : Nat) (hm : m < 2) :
    phase (v "accBase") 3 (v "f" + 1) m1 (g3 v tanf sp a r) *
      (∏ b ∈ Finset.range (v "f" + 1), if m1.testBit b then
        ventSign v tb (v "tOff" * 4096) b (g13 v tanf sp a r m1 m m2) else 1) = 1 := by
  rw [g3_phase v tanf sp a r h m1, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro b hb
  rw [ventSign_eq v h tanf tb (v "tOff") b (addr v r) (Finset.mem_range.mp hb) hlaw _
    (fun lo hlo ↦ g13_low v tanf sp a r h m1 m m2 lo hm hlo)
    (fun hi hhi ↦ g13_high v tanf sp a r h m1 m m2 hi hm hhi)]
  change (if m1.testBit b then (if (t1 v tanf r).testBit b then (-1 : ℂ) else 1) else 1) *
    (if m1.testBit b then (if (t1 v tanf r).testBit b then -1 else 1) else 1) = 1
  cases m1.testBit b <;> cases (t1 v tanf r).testBit b <;> simp

theorem second_vent_cancel (v : String → Nat) (h : Layout v) (tanf tb : Nat → Nat)
    (hlaw : VentLaw v tanf tb (v "tOff" + 2 ^ v "w4"))
    (sp : Nat → Bool) (a r m1 m2 : Nat) :
    phase (v "accBase") 3 (v "f" + 1) m2 (g8 v tanf sp a r m1) *
      (∏ b ∈ Finset.range (v "f" + 1), if m2.testBit b then
        ventSign v tb ((v "tOff" + 2 ^ v "w4") * 4096) b
          (g13 v tanf sp a r m1 1 m2) else 1) = 1 := by
  rw [g8_phase v tanf sp a r h m1 m2, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro b hb
  rw [ventSign_eq v h tanf tb _ b (addr v r) (Finset.mem_range.mp hb) hlaw _
    (fun lo hlo ↦ g13_low v tanf sp a r h m1 1 m2 lo (by decide) hlo)
    (fun hi hhi ↦ g13_high v tanf sp a r h m1 1 m2 hi (by decide) hhi)]
  change (if m2.testBit b then (if (t2 v tanf r).testBit b then (-1 : ℂ) else 1) else 1) *
    (if m2.testBit b then (if (t2 v tanf r).testBit b then -1 else 1) else 1) = 1
  cases m2.testBit b <;> cases (t2 v tanf r).testBit b <;> simp

end Phases

section FlagCancellation

/-- Arithmetic of the actual two's-complement word, including the zero subtrahend. -/
theorem encoded_correction (bits p a s : Nat) (hp : p ≤ 2 ^ bits) (ha : a < p) (hs : s < p) :
    let b := (a + (2 ^ (bits + 1) - s) % 2 ^ (bits + 1)) % 2 ^ (bits + 1)
    b.testBit bits = decide (a < s) ∧
      HoareModAddBackChain.result bits p b = if a < s then a + p - s else a - s := by
  have hn : 2 ^ (bits + 1) = 2 * 2 ^ bits := by rw [pow_succ]; omega
  have hp0 := Nat.two_pow_pos bits
  dsimp only
  by_cases hz : s = 0
  · subst s
    have hal : a < 2 ^ bits := by omega
    simp only [Nat.sub_zero, Nat.mod_self, Nat.add_zero,
      Nat.mod_eq_of_lt (show a < 2 ^ (bits + 1) by omega),
      Nat.testBit_eq_false_of_lt hal, Nat.not_lt_zero, decide_false, ite_false]
    simp [HoareModAddBackChain.result, HoareModAddBackChain.wrap,
      Nat.testBit_eq_false_of_lt hal, Nat.mod_eq_of_lt (show a < 2 ^ (bits + 1) by omega)]
  have hword : (2 ^ (bits + 1) - s) % 2 ^ (bits + 1) = 2 ^ (bits + 1) - s :=
    Nat.mod_eq_of_lt (by omega)
  rw [hword]
  by_cases hw : a < s
  · have hb : a + (2 ^ (bits + 1) - s) < 2 ^ (bits + 1) := by omega
    have hdiv : (a + (2 ^ (bits + 1) - s)) / 2 ^ bits = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hbit : (a + (2 ^ (bits + 1) - s)).testBit bits = true := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [Nat.mod_eq_of_lt hb, hbit, ite_eq_left hw, decide_eq_true hw]
    refine ⟨rfl, ?_⟩
    unfold HoareModAddBackChain.result HoareModAddBackChain.wrap
    rw [hbit]
    simp only [ite_true, one_mul]
    rw [show a + (2 ^ (bits + 1) - s) + p = 2 ^ (bits + 1) + (a + p - s) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have hb : (a + (2 ^ (bits + 1) - s)) % 2 ^ (bits + 1) = a - s := by
      rw [show a + (2 ^ (bits + 1) - s) = 2 ^ (bits + 1) + (a - s) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hal : a - s < 2 ^ bits := by omega
    rw [hb, Nat.testBit_eq_false_of_lt hal, ite_eq_right hw, decide_eq_false hw]
    refine ⟨rfl, ?_⟩
    simp [HoareModAddBackChain.result, HoareModAddBackChain.wrap,
      Nat.testBit_eq_false_of_lt hal, Nat.mod_eq_of_lt (show a - s < 2 ^ (bits + 1) by omega)]

/-- The comparison cube recomputes exactly the measured sign; no correctness is assumed. -/
theorem comparison_sign (v : String → Nat) (h : Layout v) (tanf : Nat → Nat) (a r s : Nat)
    (ha : a < v "trunc") (hs : s < v "trunc")
    (hfirst : t1 v tanf r = (2 ^ (v "f" + 1) - s) % 2 ^ (v "f" + 1))
    (hsecond : t2 v tanf r = 2 ^ (v "f" + 1) - (v "trunc" - s)) :
    HoareCompareSweep.comparisonPhase (v "f" + 1) (t2 v tanf r) (accOut v tanf a r) =
      if wrapB v tanf a r then -1 else 1 := by
  obtain ⟨hw, ho⟩ := encoded_correction (v "f") (v "trunc") a s h.trunc_le ha hs
  have hb : bsum v tanf a r =
      (a + (2 ^ (v "f" + 1) - s) % 2 ^ (v "f" + 1)) % 2 ^ (v "f" + 1) := by
    unfold bsum
    rw [hfirst]
  have hn : 2 ^ (v "f" + 1) = 2 * 2 ^ v "f" := by rw [pow_succ]; omega
  have hp := h.trunc_le
  have hp0 := Nat.two_pow_pos (v "f")
  unfold HoareCompareSweep.comparisonPhase wrapB
  rw [accOut_eq_result, hb, hw, ho, hsecond]
  by_cases has : a < s
  · simp only [ite_eq_left has, decide_eq_true has, ite_true]
    rw [ite_eq_left (by omega)]
  · simp only [ite_eq_right has, decide_eq_false has, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by omega)]

theorem flag_compare_cancel (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (sp : Nat → Bool) (a r s m1 : Nat) (ha : a < v "trunc") (hs : s < v "trunc")
    (hfirst : t1 v tanf r = (2 ^ (v "f" + 1) - s) % 2 ^ (v "f" + 1))
    (hsecond : t2 v tanf r = 2 ^ (v "f" + 1) - (v "trunc" - s)) :
    phase (flag v) 1 1 1 (g6 v tanf sp a r m1) *
      HoareCompareSweep.comparisonPhase (v "f" + 1) (t2 v tanf r) (accOut v tanf a r) = 1 := by
  rw [g6_phase v tanf sp a r h m1 1, comparison_sign v h tanf a r s ha hs hfirst hsecond]
  cases wrapB v tanf a r <;> norm_num

end FlagCancellation


#verify_clean copy_step
#verify_clean flag_copy_step
#verify_clean flag_readout_step
#verify_clean first_vent_cancel
#verify_clean second_vent_cancel
#verify_clean encoded_correction
#verify_clean flag_compare_cancel

end FormalRV.Audit.Gidney2025.HoareLoop4StepChannel
