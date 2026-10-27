import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepSideFactors

/-!
# Fourth-loop step: reading weights and reading-independent labels

This module shows that the fourth-loop step's reading weights sum to one (`readW_sum`), and that off the
step's record band neither the add-back output (`s14gL_offB`) nor a statement-15 side (`s15LabelL_offB`)
depends on the readings.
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
open HoareLoop4Admission (stepSize)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open HoareTailRow (mem_wordCells)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The reading weights of statement 15 sum to one. -/
theorem readW_sum (v : String → Nat) : ∑ q : R15 v, readW v q = 1 := by
  have hm (c : ℂ) (b : Bool) :
      ∑ m : Fin (2 ^ 1), (if m.val.testBit 0 = b then c else 0) = c := by
    rw [show (2 : Nat) ^ 1 = 2 from rfl, Fin.sum_univ_two]
    cases b <;> simp
  simp only [readW, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  simp only [one_div, inv_pow]
  field_simp
  ring

/-- Off the step's record band, the add-back output does not depend on the readings. -/
theorem s14gL_offB (v : String → Nat) (h : Layout v) (r r' : Fin (2 ^ (v "f" + 1)))
    (m m' : Fin (2 ^ 1)) (u : Nat → Bool) (w : Nat) (hw : w < v "dim")
    (hB : w < v "cb" ∨ v "cb" + stepSize v ≤ w) :
    s14gL v r m u w = s14gL v r' m' u w := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hfix : ¬ (w = nextBase v + v "f") := by omega
  unfold s14gL label HoareConstAddCoherent.labIn
  simp only [if_neg hfix]
  split_ifs <;> first
    | rfl
    | rw [testBit_bitWord _ _ _ hw, testBit_bitWord _ _ _ hw,
        HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
          (fun k hk ↦ by omega),
        HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ (fun k hk ↦ by omega)
          (fun k hk ↦ by omega)]

/-- Off the step's record band, a statement-15 side does not depend on the readings. -/
theorem s15LabelL_offB (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (q q' : R15 v)
    (u : Nat → Bool) (hu : Meets (extCells v) u) (w : Nat) (hw : w < v "dim")
    (hB : w < v "cb" ∨ v "cb" + stepSize v ≤ w) :
    s15LabelL v aenv q u w = s15LabelL v aenv q' u w := by
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have indep (r r' : Fin (2 ^ (v "f" + 1))) (m m' : Fin (2 ^ 1)) :
      s14LabelL v r m u w = s14LabelL v r' m' u w :=
    s14gL_offB v h r r' m m' u w hw hB
  have sel (m2 : Fin (2 ^ (v "f" + 1))) (r : Fin (2 ^ (v "f" + 1))) (m : Fin (2 ^ 1)) :
      s15LabelL v aenv (Sum.inl (m2, (r, m))) u w = s14LabelL v r m u w := by
    show HoareXReadoutInstrument.branch (v "accBase") 3 (rec2 v) (v "f" + 1) m2.val
      (out2 v aenv (s14LabelL v r m u)) w = s14LabelL v r m u w
    have hpost := s14_transfer v h r m u hu
    obtain ⟨_, hr0, _, _⟩ := s14LabelL_facts v h r m u
    by_cases hd : ∃ k < v "f" + 1, w = v "accBase" + 3 * k
    · obtain ⟨k, hk, rfl⟩ := hd
      rw [HoareXReadoutInstrument.branch_data _ _ _ _ _ _ (by decide)
          (fun a b _ _ ↦ by unfold rec2; omega) k hk, hr0 k hk]
    have hd' : ∀ k < v "f" + 1, w ≠ v "accBase" + 3 * k := fun k hk he ↦ hd ⟨k, hk, he⟩
    rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hd' (fun k hk ↦ by unfold rec2; omega)]
    by_cases hpp : v "ppBase" ≤ w ∧ w < v "ppBase" + 2 ^ (v "w4")
    · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ (v "w4"), w = v "ppBase" + j :=
        ⟨w - v "ppBase", by omega, by omega⟩
      have e1 : out2 v aenv (s14LabelL v r m u) (v "ppBase" + j) = false :=
        HoareLookupWriters.label_pp (HoareLoop4ComparisonLookup.values v) _ _ _ j hj
      rw [e1]
      exact (hpost (v "ppBase" + j, false) (by
        have hm : (v "ppBase" + j, false) ∈ ppZ v := (mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩
        simp only [postCells, List.mem_append]; tauto)).symm
    · exact out2_off v h aenv _ hpost w hw (by omega) hd'
  rcases q with ⟨m2, r, m⟩ | ⟨r, m⟩ <;> rcases q' with ⟨m2', r', m'⟩ | ⟨r', m'⟩
  · rw [sel, sel]
    exact indep _ _ _ _
  · rw [sel]
    exact indep _ _ _ _
  · rw [sel]
    exact indep _ _ _ _
  · exact indep _ _ _ _

#verify_clean readW_sum
#verify_clean s14gL_offB
#verify_clean s15LabelL_offB

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
