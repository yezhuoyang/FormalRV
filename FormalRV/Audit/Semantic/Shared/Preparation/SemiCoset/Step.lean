import FormalRV.Audit.Semantic.Shared.Arithmetic.ConstCarry.Compare
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance
import FormalRV.Audit.Semantic.Shared.Composition.MixMargAction

/-!
# One step of the semiclassical coset preparation

Zalka's semiclassical coset preparation (Gouzien–Sangouard's `jcCosetInit`, one padding bit per
step): a control in `|+⟩` adds the constant `K` into the register (`ConstCarry.ctrlAdd_mix`), the
control is measured in the `X` basis into a record, and on outcome `1` it is reset and the
comparator's sign `(−1)^[z ≥ K]` (`ConstCarry.cmp_pair`, with `Kb = 2^nL − K`) undoes the minus
sign that outcome put on the added branch.  On a label pair whose register value is below `K`
and whose scratch and records are clear, the step, its records forgotten, is
`½ Σ_{a,b} |F + aK⟩⟨G + bK|` (`step_pair`): the register in the superposition of not adding and
adding `K`, every other wire as it was.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Shared.SemiCoset

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf proj_outerOf embedU_X_pair embedU_H_outer
  rzPhase)
open FormalRV.QParamSpec.Meaning (forgetRest)
open FormalRV.QParamSpec.BasisRail (bitWord testBit_bitWord)
open FormalRV.Audit.Shared.WordContract (word outer_label_word forgetRest_word_pair clrN
  testBit_clrN)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.Hoare (writeCell_pair_clean XCov_writeCell)
open FormalRV.QParamSpec.Basis
  (mix mix_smul cEval_mix XCov XCov_useq XCov_skip XCov_X XCov_H XCov_meas)
open FormalRV.Audit.Shared.ConstCarry
open Matrix

/-! ## Measured conditionals and forgetting, on pairs of labels -/

theorem meas_true_pair {dim n : Nat} (hn : n < dim) (T E : BaseCom dim) {f g : Nat → Bool}
    (hf : f n = true) (hg : g n = true) :
    c_eval (Com.meas n T E) (outerOf dim f g) = c_eval T (outerOf dim f g) := by
  rw [c_eval_meas, proj_outerOf dim n hn true f g, proj_outerOf dim n hn false f g]
  simp [hf, hg, c_eval_zero]

theorem meas_false_pair {dim n : Nat} (hn : n < dim) (T E : BaseCom dim) {f g : Nat → Bool}
    (hf : f n = false) (hg : g n = false) :
    c_eval (Com.meas n T E) (outerOf dim f g) = c_eval E (outerOf dim f g) := by
  rw [c_eval_meas, proj_outerOf dim n hn true f g, proj_outerOf dim n hn false f g]
  simp [hf, hg, c_eval_zero]

/-- forgetting wires of a pair through the words it packs -/
theorem forgetRest_outerOf (dim : Nat) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (f g : Nat → Bool) :
    forgetRest dim rs (outerOf dim f g) =
      (if ∀ w ∈ rs, f w = g w then (1 : ℂ) else 0) •
        (word dim (clrN rs (bitWord f dim)) * (word dim (clrN rs (bitWord g dim)))ᴴ) := by
  rw [outer_label_word, forgetRest_word_pair dim rs hrs]
  congr 1
  have e : (∀ w ∈ rs, (bitWord f dim).testBit w = (bitWord g dim).testBit w) ↔
      (∀ w ∈ rs, f w = g w) := by
    constructor
    · intro h w hw
      have := h w hw
      rwa [testBit_bitWord _ _ _ (hrs w hw), testBit_bitWord _ _ _ (hrs w hw)] at this
    · intro h w hw
      rw [testBit_bitWord _ _ _ (hrs w hw), testBit_bitWord _ _ _ (hrs w hw), h w hw]
  by_cases h : ∀ w ∈ rs, f w = g w
  · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (e.mp h'))]

/-- forgetting clear wires of a pair changes nothing -/
theorem forgetRest_outerOf_clear (dim : Nat) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    {f g : Nat → Bool} (hf : ∀ w ∈ rs, f w = false) (hg : ∀ w ∈ rs, g w = false) :
    forgetRest dim rs (outerOf dim f g) = outerOf dim f g := by
  rw [outer_label_word]
  exact FormalRV.Audit.Shared.WordContract.forgetRest_word_pair_clean dim rs hrs
    (fun w hw ↦ by rw [testBit_bitWord _ _ _ (hrs w hw), hf w hw])
    (fun w hw ↦ by rw [testBit_bitWord _ _ _ (hrs w hw), hg w hw])

/-- a forgotten wire set on both labels is as if it were clear -/
theorem forgetRest_outerOf_set (dim : Nat) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim) {w : Nat}
    (hw : w ∈ rs) (f g : Nat → Bool) :
    forgetRest dim rs (outerOf dim (update f w true) (update g w true)) =
      forgetRest dim rs (outerOf dim (update f w false) (update g w false)) := by
  rw [forgetRest_outerOf dim rs hrs, forgetRest_outerOf dim rs hrs]
  have hagree : (∀ v ∈ rs, update f w true v = update g w true v) ↔
      (∀ v ∈ rs, update f w false v = update g w false v) := by
    constructor <;> intro h v hv <;> have := h v hv <;> by_cases e : v = w <;>
      simp_all [update]
  have hclr : ∀ h : Nat → Bool, clrN rs (bitWord (update h w true) dim) =
      clrN rs (bitWord (update h w false) dim) := fun h ↦ by
    apply Nat.eq_of_testBit_eq
    intro q
    rw [testBit_clrN, testBit_clrN]
    by_cases hq : q ∈ rs
    · rw [ite_eq_left hq, ite_eq_left hq]
    · rw [ite_eq_right hq, ite_eq_right hq]
      by_cases hqd : q < dim
      · rw [testBit_bitWord _ _ _ hqd, testBit_bitWord _ _ _ hqd,
          update_neq _ _ _ _ (fun (e : q = w) ↦ hq (e ▸ hw)),
          update_neq _ _ _ _ (fun (e : q = w) ↦ hq (e ▸ hw))]
      · rw [FormalRV.QParamSpec.BasisRail.testBit_bitWord_high _ _ _ (by omega),
          FormalRV.QParamSpec.BasisRail.testBit_bitWord_high _ _ _ (by omega)]
  by_cases h : ∀ v ∈ rs, update f w true v = update g w true v
  · rw [ite_eq_left h, ite_eq_left (hagree.mp h), hclr f, hclr g]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hagree.mpr h')), zero_smul, zero_smul]

/-! ## The step -/

section Step

variable {dim : Nat} (zB cB nL ctl K r0 rec rc : Nat)

/-- one step: `H(ctl)`, the controlled addition of `K`, `H(ctl)`, the control measured into
`rec`, and on `1` the control reset and the comparator's sign with `Kb = 2^nL − K` -/
noncomputable def stepCom : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H ctl))
    (Com.useq (ctrlAddCom zB cB nL ctl K r0)
      (Com.useq (Com.embedU (BaseUCom.H ctl))
        (Com.useq (writeCell dim ctl rec)
          (Com.meas rec (Com.useq (Com.embedU (BaseUCom.X ctl)) (cmpCom zB cB nL (2 ^ nL - K) rc))
            Com.cskip))))

/-- the register's value with `K` added when `a` -/
def cosetLab (F : Nat → Bool) (a : Bool) : Nat → Bool := fun w ↦
  if zB ≤ w ∧ w < zB + nL then ((if a then K else 0) + zWord zB nL F).testBit (w - zB) else F w

/-- The step's wires: the adder's and the comparator's layouts on one register and carry band
(the comparator's top carry may be the control), and the control's record apart. -/
structure StepLay (dim zB cB nL ctl r0 rec rc : Nat) : Prop where
  add : AddLay dim zB cB nL ctl r0
  cmp : CmpLay dim zB cB nL rc
  hrec : rec < dim
  rec_z : rec < zB ∨ zB + nL ≤ rec
  rec_c : rec < cB ∨ cB + nL ≤ rec
  rec_ctl : rec ≠ ctl
  rec_r0 : rec < r0 ∨ r0 + (nL - 1) ≤ rec
  rec_rc : rec < rc ∨ rc + (nL - 1) ≤ rec
  r0_rc : r0 + (nL - 1) ≤ rc ∨ rc + (nL - 1) ≤ r0
  ctl_rc : ctl < rc ∨ rc + (nL - 1) ≤ ctl
  r0_c : r0 + (nL - 1) ≤ cB ∨ cB + nL ≤ r0

set_option hygiene false in
/-- `step_facts ly` puts the facts of the step layout `ly`, including those of its adder and its
comparison, in the context, for `omega`. -/
macro "step_facts" ly:term : tactic => `(tactic| (
  add_facts ($ly).add; cmp_facts ($ly).cmp
  have := ($ly).hrec; have := ($ly).rec_z; have := ($ly).rec_c; have := ($ly).rec_ctl
  have := ($ly).rec_r0; have := ($ly).rec_rc; have := ($ly).r0_rc; have := ($ly).ctl_rc
  have := ($ly).r0_c))

/-- the labels a step admits: control, carries and records clear -/
def StepClean (F : Nat → Bool) : Prop :=
  F ctl = false ∧ CarriesClear cB nL F ∧ (∀ k, k < nL - 1 → F (r0 + k) = false) ∧
    F rec = false ∧ ∀ k, k < nL - 1 → F (rc + k) = false

variable {zB cB nL ctl K r0 rec rc}

/-- the tail after the second `H`, on a pair whose control values agree or not -/
theorem tail_pair (Ly : StepLay dim zB cB nL ctl r0 rec rc) (X Y : Nat → Bool)
    (hXr : X rec = false) (hYr : Y rec = false)
    (hXc : CarriesClear cB nL (update (update X rec true) ctl false) ∧
      ∀ k, k < nL - 1 → (update (update X rec true) ctl false) (rc + k) = false)
    (hYc : CarriesClear cB nL (update (update Y rec true) ctl false) ∧
      ∀ k, k < nL - 1 → (update (update Y rec true) ctl false) (rc + k) = false) :
    c_eval (Com.useq (writeCell dim ctl rec)
        (Com.meas rec (Com.useq (Com.embedU (BaseUCom.X ctl)) (cmpCom zB cB nL (2 ^ nL - K) rc))
          Com.cskip)) (outerOf dim X Y) =
      if X ctl = Y ctl then
        (if X ctl then
          (cmpSign zB nL (2 ^ nL - K) (update (update X rec true) ctl false) *
            star (cmpSign zB nL (2 ^ nL - K) (update (update Y rec true) ctl false))) •
            ((1 / 2 : ℂ) ^ (FormalRV.QParamSpec.Hoare.loopRecs (fun k ↦ [rc + k]) (nL - 1)).length •
              mix dim (FormalRV.QParamSpec.Hoare.loopRecs (fun k ↦ [rc + k]) (nL - 1))
                (outerOf dim (update (update X rec true) ctl false)
                  (update (update Y rec true) ctl false)))
        else outerOf dim X Y)
      else 0 := by
  step_facts Ly
  rw [c_eval_useq, writeCell_pair_clean dim ctl rec (by omega) (by omega) X Y hXr hYr]
  by_cases hxy : X ctl = Y ctl
  · rw [ite_eq_left hxy, ite_eq_left hxy, one_smul]
    cases hx : X ctl
    · rw [hx] at hxy
      rw [meas_false_pair (by omega) _ _ (by rw [update_at _ _ _ _ rfl])
          (by rw [update_at _ _ _ _ rfl, ← hxy]), c_eval_skip, ite_eq_right (by simp)]
      have e1 : update X rec false = X := by
        conv_lhs => rw [← hXr]
        exact update_self X rec
      have e2 : update Y rec false = Y := by
        conv_lhs => rw [← hYr]
        exact update_self Y rec
      rw [← hxy, e1, e2]
    · rw [hx] at hxy
      rw [meas_true_pair (by omega) _ _ (by rw [update_at _ _ _ _ rfl])
          (by rw [update_at _ _ _ _ rfl, ← hxy]), c_eval_useq, embedU_X_pair dim ctl (by omega),
        one_smul, ite_eq_left rfl]
      simp only [update_neq _ _ _ _ (Ne.symm Ly.rec_ctl), hx, ← hxy, Bool.not_true]
      exact cmp_pair Ly.cmp _ _ hXc hYc
  · rw [ite_eq_right hxy, ite_eq_right hxy, zero_smul, c_eval_zero]

theorem upd3 {X : Nat → Bool} (hne : rec ≠ ctl) (c : Bool) :
    update (update (update X ctl c) rec true) ctl false = update (update X rec true) ctl false := by
  rw [update_comm _ ctl rec _ _ (Ne.symm hne), update_idem]

/-- the second `H` and the tail -/
theorem rest_pair (Ly : StepLay dim zB cB nL ctl r0 rec rc) (X Y : Nat → Bool)
    (hXr : X rec = false) (hYr : Y rec = false)
    (hXc : CarriesClear cB nL (update (update X rec true) ctl false) ∧
      ∀ k, k < nL - 1 → (update (update X rec true) ctl false) (rc + k) = false)
    (hYc : CarriesClear cB nL (update (update Y rec true) ctl false) ∧
      ∀ k, k < nL - 1 → (update (update Y rec true) ctl false) (rc + k) = false) :
    c_eval (Com.useq (Com.embedU (BaseUCom.H ctl)) (Com.useq (writeCell dim ctl rec)
        (Com.meas rec (Com.useq (Com.embedU (BaseUCom.X ctl)) (cmpCom zB cB nL (2 ^ nL - K) rc))
          Com.cskip))) (outerOf dim X Y) =
      (1 / 2 : ℂ) • outerOf dim (update X ctl false) (update Y ctl false) +
        ((if X ctl then (-1 : ℂ) else 1) * (if Y ctl then (-1 : ℂ) else 1) * (1 / 2)) •
          ((cmpSign zB nL (2 ^ nL - K) (update (update X rec true) ctl false) *
            star (cmpSign zB nL (2 ^ nL - K) (update (update Y rec true) ctl false))) •
            ((1 / 2 : ℂ) ^ (FormalRV.QParamSpec.Hoare.loopRecs (fun k ↦ [rc + k]) (nL - 1)).length •
              mix dim (FormalRV.QParamSpec.Hoare.loopRecs (fun k ↦ [rc + k]) (nL - 1))
                (outerOf dim (update (update X rec true) ctl false)
                  (update (update Y rec true) ctl false)))) := by
  step_facts Ly
  have hne : rec ≠ ctl := Ly.rec_ctl
  have hr : ∀ (Z : Nat → Bool) (c : Bool), Z rec = false → update Z ctl c rec = false :=
    fun Z c h ↦ by rw [update_neq _ _ _ _ hne]; exact h
  rw [c_eval_useq, embedU_H_outer dim ctl (by omega) X Y]
  simp only [c_eval_add, c_eval_smul]
  rw [tail_pair Ly _ _ (hr X false hXr) (hr Y false hYr) (by rw [upd3 hne]; exact hXc)
      (by rw [upd3 hne]; exact hYc),
    tail_pair Ly _ _ (hr X false hXr) (hr Y true hYr) (by rw [upd3 hne]; exact hXc)
      (by rw [upd3 hne]; exact hYc),
    tail_pair Ly _ _ (hr X true hXr) (hr Y false hYr) (by rw [upd3 hne]; exact hXc)
      (by rw [upd3 hne]; exact hYc),
    tail_pair Ly _ _ (hr X true hXr) (hr Y true hYr) (by rw [upd3 hne]; exact hXc)
      (by rw [upd3 hne]; exact hYc)]
  simp only [update_at _ _ _ _ rfl, upd3 hne, ite_true, ite_false, Bool.false_eq_true,
    Bool.true_eq_false, smul_zero, add_zero, zero_add]

/-- the adder's output on a label with the control set to `a` -/
abbrev addLab (zB cB nL ctl K : Nat) (F : Nat → Bool) (a : Bool) : Nat → Bool :=
  revLab zB cB nL ctl K (update F ctl a) 0

theorem zWord_update_off {F : Nat → Bool} {w : Nat} (hw : w < zB ∨ zB + nL ≤ w) (v : Bool) :
    zWord zB nL (update F w v) = zWord zB nL F :=
  FormalRV.QParamSpec.Hoare.bitWord_congr _ _ nL (fun j hj ↦ update_neq _ _ _ _ (by omega))

/-- the adder's output with the control cleared is the coset label -/
theorem addLab_clear (Ly : StepLay dim zB cB nL ctl r0 rec rc) {F : Nat → Bool} (hF : F ctl = false)
    (a : Bool) : update (addLab zB cB nL ctl K F a) ctl false = cosetLab zB nL K F a := by
  step_facts Ly
  funext w
  unfold addLab revLab cosetLab
  rw [zWord_update_off (by omega), show addC ctl K (update F ctl a) = (if a then K else 0) by
    unfold addC; rw [update_at _ _ _ _ rfl]]
  by_cases hw : w = ctl
  · rw [hw, update_at _ _ _ _ rfl, ite_eq_right (by omega), hF]
  · rw [update_neq _ _ _ _ hw]
    simp only [Nat.add_zero]
    split_ifs <;> first | rfl | omega | (rw [update_neq _ _ _ _ hw])

theorem addLab_ctl (Ly : StepLay dim zB cB nL ctl r0 rec rc) (F : Nat → Bool) (a : Bool) :
    addLab zB cB nL ctl K F a ctl = a := by
  step_facts Ly
  unfold addLab revLab
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    update_at _ _ _ _ rfl]

theorem addLab_off (Ly : StepLay dim zB cB nL ctl r0 rec rc) (F : Nat → Bool) (a : Bool) {w : Nat}
    (hz : w < zB ∨ zB + nL ≤ w) (hwc : w ≠ ctl) : addLab zB cB nL ctl K F a w = F w := by
  step_facts Ly
  unfold addLab revLab
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    update_neq _ _ _ _ hwc]

theorem cosetLab_off {F : Nat → Bool} (a : Bool) {w : Nat} (hz : w < zB ∨ zB + nL ≤ w) :
    cosetLab zB nL K F a w = F w := by
  unfold cosetLab; rw [ite_eq_right (by omega)]

/-- the coset label's register holds the sum -/
theorem zWord_cosetLab {F : Nat → Bool} (a : Bool)
    (hv : (if a then K else 0) + zWord zB nL F < 2 ^ nL) :
    zWord zB nL (cosetLab zB nL K F a) = (if a then K else 0) + zWord zB nL F := by
  have e : zWord zB nL (cosetLab zB nL K F a) =
      bitWord (((if a then K else 0) + zWord zB nL F).testBit) nL :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ nL (fun j hj ↦ by
      unfold cosetLab; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left])
  rw [e, FormalRV.QParamSpec.Hoare.bitWord_testBit_lt hv]

/-- the comparator reads the added branch: its sign is `(−1)^a` -/
theorem cmpSign_coset {F : Nat → Bool} (hK0 : 0 < K) (hK2 : 2 * K ≤ 2 ^ nL)
    (hu : zWord zB nL F < K) (a : Bool) {X : Nat → Bool}
    (hX : zWord zB nL X = zWord zB nL (cosetLab zB nL K F a)) :
    cmpSign zB nL (2 ^ nL - K) X = if a then (-1 : ℂ) else 1 := by
  have hv : (if a then K else 0) + zWord zB nL F < 2 ^ nL := by split <;> omega
  unfold cmpSign
  rw [cin, hX, zWord_cosetLab a hv, ← FormalRV.QParamSpec.BasisCarryTree.testBit_add_top _ _ _
    (by omega) hv]
  cases a
  · rw [Nat.testBit_lt_two_pow (by simp only [Bool.false_eq_true, ite_false]; omega)]
    rfl
  · have e : 2 ^ nL - K + ((if true = true then K else 0) + zWord zB nL F) =
        2 ^ nL + zWord zB nL F := by simp only [ite_true]; omega
    rw [e, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
    exact FormalRV.Shor.ProgramAdapters.CircPairRail.rzPhase_neg_pi_true

theorem mem_addRecs {nL K r0 w : Nat} (h2 : 2 ≤ nL) (hw : w ∈ addRecs nL K r0) :
    ∃ k, k < nL - 1 ∧ w = r0 + k := by
  unfold addRecs at hw
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨k, hk, hw'⟩ := FormalRV.QParamSpec.Hoare.mem_loopRecs h
    rw [List.mem_singleton] at hw'
    exact ⟨k, by omega, hw'⟩
  · split at h
    · rw [List.mem_singleton] at h; exact ⟨nL - 2, by omega, h⟩
    · simp at h

/-- the rest of the step after the adder -/
noncomputable abbrev restCom (zB cB nL ctl K rec rc : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H ctl)) (Com.useq (writeCell dim ctl rec)
    (Com.meas rec (Com.useq (Com.embedU (BaseUCom.X ctl)) (cmpCom zB cB nL (2 ^ nL - K) rc))
      Com.cskip))

/-- one branch of the first `H`: the control set to `a` and `b`, the adder, the rest, the
records forgotten -/
theorem branch_pair (Ly : StepLay dim zB cB nL ctl r0 rec rc) (hK0 : 0 < K) (hK2 : 2 * K ≤ 2 ^ nL)
    {F G : Nat → Bool} (hF : StepClean cB nL ctl r0 rec rc F) (hG : StepClean cB nL ctl r0 rec rc G)
    (hFu : zWord zB nL F < K) (hGu : zWord zB nL G < K) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (hrsZ : ∀ w ∈ rs, w < zB ∨ zB + nL ≤ w) (hRa : ∀ w ∈ addRecs nL K r0, w ∈ rs) (hrec : rec ∈ rs)
    (hRc : ∀ w ∈ FormalRV.QParamSpec.Hoare.loopRecs (fun k ↦ [rc + k]) (nL - 1), w ∈ rs)
    (hFr : ∀ w ∈ rs, F w = false) (hGr : ∀ w ∈ rs, G w = false) (a b : Bool) :
    forgetRest dim rs (c_eval (restCom (dim := dim) zB cB nL ctl K rec rc)
        (c_eval (ctrlAddCom zB cB nL ctl K r0) (outerOf dim (update F ctl a) (update G ctl b)))) =
      outerOf dim (cosetLab zB nL K F a) (cosetLab zB nL K G b) := by
  step_facts Ly
  have hne : rec ≠ ctl := Ly.rec_ctl
  have hAc : ∀ (H : Nat → Bool) (c : Bool), StepClean cB nL ctl r0 rec rc H →
      AddClean cB nL r0 (update H ctl c) := fun H c hH ↦
    ⟨fun j hj ↦ by rw [update_neq _ _ _ _ (by omega)]; exact hH.2.1 j (by omega),
      fun k hk ↦ by rw [update_neq _ _ _ _ (by omega)]; exact hH.2.2.1 k hk⟩
  -- the labels the comparator sees
  have hX : ∀ (H : Nat → Bool) (c : Bool), StepClean cB nL ctl r0 rec rc H →
      update (update (addLab zB cB nL ctl K H c) rec true) ctl false =
        update (cosetLab zB nL K H c) rec true := fun H c hH ↦ by
    rw [update_comm _ rec ctl _ _ hne, addLab_clear Ly hH.1]
  have hXc : ∀ (H : Nat → Bool) (c : Bool), StepClean cB nL ctl r0 rec rc H →
      CarriesClear cB nL (update (update (addLab zB cB nL ctl K H c) rec true) ctl false) ∧
        ∀ k, k < nL - 1 → (update (update (addLab zB cB nL ctl K H c) rec true) ctl false) (rc + k) =
          false := fun H c hH ↦ by
    rw [hX H c hH]
    refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩
    · rw [update_neq _ _ _ _ (by omega), cosetLab_off c (by omega)]; exact hH.2.1 j hj
    · rw [update_neq _ _ _ _ (by omega), cosetLab_off c (by omega)]; exact hH.2.2.2.2 k hk
  have hrestX : ∀ w ∈ addRecs nL K r0, XCov dim w (restCom (dim := dim) zB cB nL ctl K rec rc) := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := mem_addRecs (by omega) hw
    exact XCov_useq dim _ _ _ (XCov_H dim _ _ (by omega)) (XCov_useq dim _ _ _
      (XCov_writeCell (by omega) (by omega)) (XCov_meas dim _ _ _ _ (by omega)
        (XCov_useq dim _ _ _ (XCov_X dim _ _ (by omega)) (cmp_xcov Ly.cmp (by omega) (by omega)
          (by omega) (by omega))) (XCov_skip dim _)))
  have hsa : ∀ c : Bool, (if c then (-1 : ℂ) else 1) * (if c then (-1 : ℂ) else 1) = 1 := by
    intro c; cases c <;> norm_num
  have hcr : ∀ (H : Nat → Bool) (c : Bool), H rec = false →
      update (cosetLab zB nL K H c) rec false = cosetLab zB nL K H c := fun H c h ↦ by
    have e : cosetLab zB nL K H c rec = false := by rw [cosetLab_off c (by omega)]; exact h
    conv_lhs => rw [← e]
    exact update_self _ _
  have hFr0 : addLab zB cB nL ctl K F a rec = false := by
    rw [addLab_off Ly F a (by omega) hne]; exact hF.2.2.2.1
  have hGr0 : addLab zB cB nL ctl K G b rec = false := by
    rw [addLab_off Ly G b (by omega) hne]; exact hG.2.2.2.1
  rw [ctrlAdd_mix Ly.add _ _ (hAc F a hF) (hAc G b hG), c_eval_smul,
    cEval_mix dim _ _ _ _ hrestX (rest_pair Ly _ _ hFr0 hGr0 (hXc F a hF) (hXc G b hG)),
    FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix dim _ rs hRa,
    FormalRV.QParamSpec.Meaning.forgetRest_add, FormalRV.QParamSpec.Meaning.forgetRest_smul,
    FormalRV.QParamSpec.Meaning.forgetRest_smul, FormalRV.QParamSpec.Meaning.forgetRest_smul,
    FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix dim _ rs hRc,
    addLab_ctl Ly, addLab_ctl Ly, hX F a hF, hX G b hG, addLab_clear Ly hF.1, addLab_clear Ly hG.1,
    cmpSign_coset hK0 hK2 hFu a (zWord_update_off (by omega) _),
    cmpSign_coset hK0 hK2 hGu b (zWord_update_off (by omega) _),
    forgetRest_outerOf_set dim rs hrs hrec, hcr F a hF.2.2.2.1, hcr G b hG.2.2.2.1,
    forgetRest_outerOf_clear dim rs hrs (fun w hw ↦ by rw [cosetLab_off a (hrsZ w hw)]; exact hFr w hw)
      (fun w hw ↦ by rw [cosetLab_off b (hrsZ w hw)]; exact hGr w hw)]
  rw [smul_smul, ← add_smul]
  convert one_smul ℂ (outerOf dim (cosetLab zB nL K F a) (cosetLab zB nL K G b)) using 2
  cases a <;> cases b <;> norm_num

/-- **One step of the semiclassical coset preparation**: on a label pair whose register value
is below `K` and whose control, carries and records are clear, the step, its records forgotten, is
`½ Σ_{a,b} |F + aK⟩⟨G + bK|` -/
theorem step_pair (Ly : StepLay dim zB cB nL ctl r0 rec rc) (hK0 : 0 < K) (hK2 : 2 * K ≤ 2 ^ nL)
    {F G : Nat → Bool} (hF : StepClean cB nL ctl r0 rec rc F) (hG : StepClean cB nL ctl r0 rec rc G)
    (hFu : zWord zB nL F < K) (hGu : zWord zB nL G < K) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (hrsZ : ∀ w ∈ rs, w < zB ∨ zB + nL ≤ w) (hRa : ∀ w ∈ addRecs nL K r0, w ∈ rs) (hrec : rec ∈ rs)
    (hRc : ∀ w ∈ FormalRV.QParamSpec.Hoare.loopRecs (fun k ↦ [rc + k]) (nL - 1), w ∈ rs)
    (hFr : ∀ w ∈ rs, F w = false) (hGr : ∀ w ∈ rs, G w = false) :
    forgetRest dim rs (c_eval (stepCom (dim := dim) zB cB nL ctl K r0 rec rc) (outerOf dim F G)) =
      (1 / 2 : ℂ) • ∑ a : Bool, ∑ b : Bool,
        outerOf dim (cosetLab zB nL K F a) (cosetLab zB nL K G b) := by
  step_facts Ly
  have e : ∀ ρ, c_eval (stepCom (dim := dim) zB cB nL ctl K r0 rec rc) ρ =
      c_eval (restCom (dim := dim) zB cB nL ctl K rec rc)
        (c_eval (ctrlAddCom zB cB nL ctl K r0) (c_eval (Com.embedU (BaseUCom.H ctl)) ρ)) :=
    fun ρ ↦ by simp only [stepCom, restCom, c_eval_useq]
  have hb := fun a b ↦ branch_pair Ly hK0 hK2 hF hG hFu hGu rs hrs hrsZ hRa hrec hRc hFr hGr a b
  rw [e, embedU_H_outer dim ctl (by omega) F G]
  simp only [hF.1, hG.1, Bool.false_eq_true, ite_false, one_mul, c_eval_add, c_eval_smul,
    FormalRV.QParamSpec.Meaning.forgetRest_add, FormalRV.QParamSpec.Meaning.forgetRest_smul,
    hb, Fintype.sum_bool, smul_add]
  abel

open FormalRV.QParamSpec.Hoare (ComAvoids ComAvoids_H ComAvoids_X) in
/-- the step never touches a wire off its register, carries, control and records -/
theorem step_avoids (Ly : StepLay dim zB cB nL ctl r0 rec rc) {w : Nat}
    (hwz : w < zB ∨ zB + nL ≤ w) (hwc : w < cB ∨ cB + nL ≤ w) (hwctl : w ≠ ctl)
    (hwr : w < r0 ∨ r0 + (nL - 1) ≤ w) (hwrec : w ≠ rec) (hwrc : w < rc ∨ rc + (nL - 1) ≤ w) :
    ComAvoids w (stepCom (dim := dim) zB cB nL ctl K r0 rec rc) := by
  step_facts Ly
  exact .useq (ComAvoids_H hwctl) (.useq (ctrlAdd_avoids Ly.add hwz (by omega) hwctl hwr)
    (.useq (ComAvoids_H hwctl) (.useq (FormalRV.QParamSpec.Hoare.ComAvoids.writeCell _ _ _ hwctl hwrec)
      (.meas _ (Ne.symm hwrec) (.useq (ComAvoids_X hwctl) (cmp_avoids Ly.cmp hwz hwc hwrc))
        .cskip))))

end Step

#verify_clean branch_pair
#verify_clean step_pair
#verify_clean step_avoids

end FormalRV.Audit.Shared.SemiCoset
