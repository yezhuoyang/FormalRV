import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepWhole
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4FramedFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4StepOutput

/-!
# Members of the framed gLoop4Step row after the copy

This module shows that the framed `gLoop4Step` row's members after the copy satisfy every premise of the
whole-step theorem (`family_premises`), and that off the record band the step's output label is the exit label
with the ensured accumulator (`out_label`). `famLab` is the member label, and `lsLabel_keep2` and
`addback_gap` record which wires the lookup, subtraction and add-back keep.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open HoareDlogTables (Tables)

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4Admission (stepSize)
open HoareLoop4StepCoherent (lab0 g1 copyBase addr)
open HoareModAddBackChain (wrap result)
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)

/-- A member's entry label after the copy. -/
noncomputable def famLab (v : String → Nat) (p : HoareLoop4Family.Index) : Nat → Bool :=
  copyAct v (lab0 v (fun q ↦ p.1.testBit q) p.2.2 p.2.1)

theorem famLab_g1 (v : String → Nat) (p : HoareLoop4Family.Index) :
    famLab v p = g1 v (fun q ↦ p.1.testBit q) p.2.2 p.2.1 := rfl

/-- The whole-step premises of a member with an accumulator below the modulus. -/
theorem family_premises (v : String → Nat) (h : Layout v) (p : HoareLoop4Family.Index)
    (hacc : p.2.2 < v "trunc") :
    (∀ k < 2 ^ v "w4", famLab v p (v "ppBase" + k) = false) ∧
    (∀ k < lk v, famLab v p (v "cb" + k) = false) ∧
    mxSubInput v (fun _ ↦ 0) (famLab v p) ∧
    (∀ q ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++ recSub v,
      famLab v p q.1 = q.2) ∧
    accW v (famLab v p) < v "trunc" := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := HoareLoop4StepCoherent.seps v h
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hq1 := Nat.two_pow_pos (half v); have hq2 := Nat.two_pow_pos (rest v)
  have hq3 := Nat.two_pow_pos (v "w4")
  have hrw : relBase v + 2 ^ half v - half v - 1 = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  have hsz := h.size
  have hband (q : Nat) (h1 : v "cb" ≤ q) (h2 : q < v "cb" + stepSize v) : famLab v p q = false :=
    HoareLoop4StepCoherent.g1_rec v _ _ _ h q ⟨h1, h2⟩
  have hreg (q : Nat) (hq : q < v "addrBase") :
      famLab v p q = lab0 v (fun q ↦ p.1.testBit q) p.2.2 p.2.1 q :=
    HoareLoop4StepCoherent.g1_reg v _ _ _ h q hq
  have hf := h.trunc_le
  have hlt : p.2.2 < 2 ^ (v "f" + 1) := by
    have : 2 ^ (v "f" + 1) = 2 * 2 ^ v "f" := by rw [pow_succ]; omega
    omega
  refine ⟨fun k hk ↦ HoareLoop4StepCoherent.g1_pp v _ _ _ h k hk,
    fun k hk ↦ hband _ (by omega) (by omega), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k hk
    rw [hreg _ (by omega)]
    exact HoareLoop4StepCoherent.lab0_rail2 v _ _ _ k (by omega)
  · intro k hk
    exact hband _ (by omega) (by omega)
  · intro k hk
    exact hband _ (by omega) (by omega)
  · intro k hk
    rw [hreg _ (by omega), HoareLoop4StepCoherent.lab0_rail0 v _ _ _ k hk, Nat.zero_testBit]
  · intro q hq
    simp only [carryZ, flagC, recAB, recFix, laterCells, recL2, recCmp, recMx2, recRelL,
      recRelH, recSub, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells,
      List.mem_singleton] at hq
    rcases hq with (((((⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩) | rfl) |
      ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)) |
      ⟨k, hk, rfl⟩)
    · dsimp only
      rw [hreg _ (by omega), Nat.zero_testBit,
        show v "accBase" + 2 + 3 * k = v "accBase" + (3 * k + 2) by omega]
      exact HoareLoop4StepCoherent.lab0_rail2 v _ _ _ k (by omega)
    · dsimp only
      rw [hreg _ (by simp only [flag, ModAddBackRow.flagW]; omega)]
      exact HoareLoop4StepCoherent.lab0_flag v _ _ _
    all_goals
      dsimp only
      first
      | exact hband _ (by omega) (by omega)
      | exact hband _ (by unfold fixSlot; omega) (by unfold fixSlot; omega)
  · have e : accW v (famLab v p) = p.2.2 := by
      apply (bitWord_eq_iff _ _ _ hlt).mpr
      intro k hk
      rw [hreg _ (by omega)]
      exact HoareLoop4StepCoherent.lab0_rail1 v _ _ _ k hk
    rw [e]
    exact hacc

theorem famLab_addrW (v : String → Nat) (h : Layout v) (p : HoareLoop4Family.Index) :
    addrW v (famLab v p) = addr v p.2.1 := by
  apply (bitWord_eq_iff _ _ _ (HoareLoop4StepCoherent.addr_lt v p.2.1)).mpr
  intro t ht
  exact HoareLoop4StepCoherent.g1_addr v _ _ _ h t ht

/-- The loop-4 label depends on the accumulator only on its value rail. -/
theorem lab0_acc_congr (v : String → Nat) (sp : Nat → Bool) (a a' r q : Nat)
    (hq : ¬ HoareLoop4StepCoherent.onRail (v "accBase") 1 (v "f" + 1) q) :
    lab0 v sp a r q = lab0 v sp a' r q := by
  unfold lab0
  split_ifs <;> first | rfl | exact absurd ‹_› hq

section keep
variable (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (f : Nat → Bool)
  (hpp : ∀ k < 2 ^ (v "w4"), f (v "ppBase" + k) = false)
  (hrec : ∀ k < lk v, f (v "cb" + k) = false)
  (hcar : ∀ k < v "f" + 1, f (v "accBase" + (3 * k + 2)) = false)
include h hpp hrec hcar

/-- The first lookup and the subtraction keep every wire off the helper block and products. -/
theorem lsLabel_keep2 (q : Nat) (hq : q < v "dim")
    (hlo : q < v "ppBase" ∨ v "ppBase" + 2 ^ (v "w4") ≤ q)
    (hhelp : q < v "accBase" ∨ v "accBase" + 3 * (v "f" + 1) ≤ q) : lsLabel v aenv f q = f q := by
  let lv := HoareLoop4LookupContract.values v
  have hh := (acc_addr v h); have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim; have he2 := h.f1
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  have hcb : v "ppBase" + 2 ^ (v "w4") ≤ v "cb" := hpt.trans hct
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
    simpa only [Nat.add_assoc] using! hcar j (by omega)
  unfold lsLabel
  rw [HoareAddNoCarryLabels.final_rest _ _ _ hc q (fun j hj ↦ by omega)]
  exact keepLk q hq hlo (fun j hj ↦ by omega)

end keep

/-- The add-back keeps the two helper-block wires past rail `f` that the spec leaves to the
spectator. -/
theorem addback_gap (v : String → Nat) (h : Layout v) (r : Fin (2 ^ (v "f" + 1)))
    (m : Fin (2 ^ 1)) (u : Nat → Bool) (c : Nat) (hc : c < 2) :
    s14LabelL v r m u (v "accBase" + 3 * (v "f" + 1) + c) =
      u (v "accBase" + 3 * (v "f" + 1) + c) := by
  unfold s14LabelL s14gL
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hh := (acc_addr v h); have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := v "w4")
  simp only [label, HoareConstAddCoherent.labIn, ModAddBackRow.flagW]
  simp (disch := omega) only [ite_eq_right]
  rw [testBit_bitWord _ _ _ (by omega)]
  exact HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _
    (by intro k hk; omega) (by intro k hk; omega)

/-- The unselected reading's statement-15 side. -/
def q0 (v : String → Nat) : R15 v := Sum.inr (⟨0, Nat.two_pow_pos _⟩, ⟨0, by norm_num⟩)

/-- Off the step's record band, the step's output label is the exit label with the ensured
accumulator. -/
theorem out_label (T : Tables) (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (hfirst : ∀ addr < 2 ^ v "w4", anf1 v aenv addr =
      encoded v (HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4") (v "i") (v "j") addr))
    (p : HoareLoop4Family.Index) (hp : p ∈ rowIdx v) (w : Nat) (hw : w < v "dim")
    (hB : w < v "cb" ∨ v "cb" + stepSize v ≤ w) :
    copyAct v (s15LabelL v aenv (q0 v) (lsLabel v aenv (famLab v p))) w =
      lab0 v (fun q ↦ p.1.testBit q)
        ((p.2.2 + HoareLoop4StepContract.contribution T v p.2.1) % v "trunc") p.2.1 w := by
  obtain ⟨_, _, hacc⟩ := (mem_rowIdx v p).mp hp
  obtain ⟨hpp, hrec, hin, hcl, _⟩ := family_premises v h p hacc
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := HoareLoop4StepCoherent.seps v h
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have hsz := h.size
  have hL : Meets (extCells v) (lsLabel v aenv (famLab v p)) :=
    lsLabel_meets v h aenv (fun _ ↦ 0) _ hpp hrec hin
      (fun q hq ↦ hcl q (by simp only [List.mem_append] at hq ⊢; tauto))
  let r0 : Fin (2 ^ (v "f" + 1)) := ⟨0, Nat.two_pow_pos _⟩
  let m0 : Fin (2 ^ 1) := ⟨0, by norm_num⟩
  have hG : s15LabelL v aenv (q0 v) (lsLabel v aenv (famLab v p)) =
      s14LabelL v r0 m0 (lsLabel v aenv (famLab v p)) := rfl
  have hpost := s14_transfer v h r0 m0 _ hL
  obtain ⟨_, hr0, hr1, _⟩ := s14LabelL_facts v h r0 m0 (lsLabel v aenv (famLab v p))
  have hcar : ∀ k < v "f" + 1, famLab v p (v "accBase" + (3 * k + 2)) = false := hin.1
  have h0 : ∀ k < v "f" + 1, famLab v p (v "accBase" + 3 * k) = false := fun k hk ↦ by
    simpa using! hin.2.2.2 k hk
  have hacW : result (v "f") (v "trunc") (accW v (lsLabel v aenv (famLab v p))) =
      (p.2.2 + HoareLoop4StepContract.contribution T v p.2.1) % v "trunc" := by
    have hx := HoareLoop4StepContract.contribution_lt T v h p.2.1
    have ht1 : HoareLoop4StepCoherent.t1 v (arrAt aenv "Tanf") p.2.1 =
        encoded v (HoareLoop4StepContract.contribution T v p.2.1) :=
      hfirst _ (HoareLoop4StepCoherent.addr_lt v p.2.1)
    have hm := HoareLoop4StepOutput.accOut_modular v h (arrAt aenv "Tanf") p.2.2 p.2.1 _ hacc hx
      ht1
    rw [HoareLoop4StepCoherent.accOut_eq_result] at hm
    rw [← hm, lsLabel_accW v h aenv _ hpp hrec h0 hcar, famLab_addrW v h p]
    have e : accW v (famLab v p) = p.2.2 := by
      have hf := h.trunc_le
      have hlt : p.2.2 < 2 ^ (v "f" + 1) := by
        have : 2 ^ (v "f" + 1) = 2 * 2 ^ v "f" := by rw [pow_succ]; omega
        omega
      apply (bitWord_eq_iff _ _ _ hlt).mpr
      intro k hk
      rw [famLab_g1, HoareLoop4StepCoherent.g1_reg v _ _ _ h _ (by omega)]
      exact HoareLoop4StepCoherent.lab0_rail1 v _ _ _ k hk
    rw [e, Nat.add_comm (anf1 v aenv (addr v p.2.1)) p.2.2]
    rfl
  rw [hG]
  by_cases hA : v "addrBase" ≤ w ∧ w < v "addrBase" + v "w4"
  · obtain ⟨t, ht, rfl⟩ : ∃ t < v "w4", w = v "addrBase" + t :=
      ⟨w - v "addrBase", by omega, by omega⟩
    have hjw : (v "j" + 1) * v "w4" ≤ v "W4" * v "w4" := Nat.mul_le_mul_right _ h.j_lt
    rw [Nat.add_mul, Nat.one_mul] at hjw
    have keepG (q : Nat) (hq : q < v "accBase" ∨ v "accBase" + 3 * (v "f" + 2) ≤ q)
        (hqp : q < v "ppBase") (hqd : q < v "dim") :
        s14LabelL v r0 m0 (lsLabel v aenv (famLab v p)) q = famLab v p q := by
      show label (v "accBase") (v "f") (nextBase v) (v "f") _ _ _ q = _
      rw [addback_readout_off v h _ _ _ _ q hqd hq (Or.inl (by omega)),
        lsLabel_keep2 v h aenv _ hpp hrec hcar q hqd (Or.inl hqp) (by omega)]
    unfold copyAct
    rw [HoareLoop4StepCoherent.copy_addr v h _ t ht, keepG _ (Or.inr (by omega)) (by omega)
      (by omega), keepG _ (Or.inr (by omega)) (by omega) (by omega),
      HoareLoop4StepCoherent.lab0_addr v _ _ _ h t ht, famLab_g1,
      HoareLoop4StepCoherent.g1_addr v _ _ _ h t ht,
      HoareLoop4StepCoherent.g1_reg v _ _ _ h _ (by omega),
      HoareLoop4StepCoherent.lab0_res v _ _ _ h _ (by omega)]
    unfold addr HoareLoop4Window.window
    rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    simp [ht]
  rw [copyAct_off v _ w (by omega)]
  by_cases hP : v "ppBase" ≤ w ∧ w < v "ppBase" + 2 ^ v "w4"
  · obtain ⟨k, hk, rfl⟩ : ∃ k < 2 ^ v "w4", w = v "ppBase" + k :=
      ⟨w - v "ppBase", by omega, by omega⟩
    rw [HoareLoop4StepCoherent.lab0_pp v _ _ _ h k hk]
    exact hpost (v "ppBase" + k, false) (by
      have hm : (v "ppBase" + k, false) ∈ ppZ v := (mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩
      simp only [postCells, List.mem_append]; tauto)
  by_cases hH : v "accBase" ≤ w ∧ w < v "accBase" + 3 * (v "f" + 2)
  · obtain ⟨k, c, hc, hk, rfl⟩ : ∃ k c, c < 3 ∧ k < v "f" + 2 ∧ w = v "accBase" + c + 3 * k :=
      ⟨(w - v "accBase") / 3, (w - v "accBase") % 3, Nat.mod_lt _ (by decide),
        by omega, by omega⟩
    by_cases hkf : k < v "f" + 1
    · interval_cases c
      · rw [show v "accBase" + 0 + 3 * k = v "accBase" + 3 * k by omega, hr0 k hkf,
          HoareLoop4StepCoherent.lab0_rail0 v _ _ _ k hkf]
      · rw [show v "accBase" + 1 + 3 * k = v "accBase" + (3 * k + 1) by omega, hr1 k hkf,
          hacW, HoareLoop4StepCoherent.lab0_rail1 v _ _ _ k hkf]
      · rw [show v "accBase" + 2 + 3 * k = v "accBase" + (3 * k + 2) by omega,
          HoareLoop4StepCoherent.lab0_rail2 v _ _ _ k (by omega)]
        exact hpost (v "accBase" + (3 * k + 2), false) (by
          have hm : (v "accBase" + (3 * k + 2), false) ∈ carryZ v :=
            (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨k, hkf, by
              simp only [Nat.zero_testBit, Prod.mk.injEq, and_true]; omega⟩
          simp only [postCells, List.mem_append]; tauto)
    have hk1 : k = v "f" + 1 := by omega
    subst hk1
    interval_cases c
    · rw [show v "accBase" + 0 + 3 * (v "f" + 1) = v "accBase" + 3 * (v "f" + 1) + 0 by omega,
        addback_gap v h r0 m0 _ 0 (by decide),
        lsLabel_keep v h aenv _ hpp hrec hcar _ (by omega) (Or.inl (by omega)) (by omega),
        famLab_g1, HoareLoop4StepCoherent.g1_reg v _ _ _ h _ (by omega)]
      exact lab0_acc_congr v _ _ _ _ _ (by unfold HoareLoop4StepCoherent.onRail; omega)
    · rw [show v "accBase" + 1 + 3 * (v "f" + 1) = v "accBase" + 3 * (v "f" + 1) + 1 by omega,
        addback_gap v h r0 m0 _ 1 (by decide),
        lsLabel_keep v h aenv _ hpp hrec hcar _ (by omega) (Or.inl (by omega)) (by omega),
        famLab_g1, HoareLoop4StepCoherent.g1_reg v _ _ _ h _ (by omega)]
      exact lab0_acc_congr v _ _ _ _ _ (by unfold HoareLoop4StepCoherent.onRail; omega)
    · rw [show v "accBase" + 2 + 3 * (v "f" + 1) = flag v by
        simp only [flag, ModAddBackRow.flagW]; omega, HoareLoop4StepCoherent.lab0_flag]
      exact hpost (flag v, false) (by
        have hm : (flag v, false) ∈ flagC v := by simp [flagC]
        simp only [postCells, List.mem_append]; tauto)
  show label (v "accBase") (v "f") (nextBase v) (v "f") _ _ _ w = _
  rw [addback_readout_off v h _ _ _ _ w hw (by omega) (by omega),
    lsLabel_keep2 v h aenv _ hpp hrec hcar w hw (by omega) (by omega), famLab_g1,
    HoareLoop4StepCoherent.g1_off v _ _ _ w (fun i hi ↦ by omega)]
  exact lab0_acc_congr v _ _ _ _ _ (by unfold HoareLoop4StepCoherent.onRail; omega)

#verify_clean famLab_g1
#verify_clean family_premises
#verify_clean famLab_addrW
#verify_clean lab0_acc_congr
#verify_clean lsLabel_keep2
#verify_clean addback_gap
#verify_clean out_label

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
