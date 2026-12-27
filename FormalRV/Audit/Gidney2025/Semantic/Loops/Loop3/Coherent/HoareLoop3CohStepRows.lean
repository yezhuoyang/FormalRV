import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohBranch
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohStep
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundFamily

/-!
# Parsed gLoop3Step row on admitted labels

This module reads the parsed `gLoop3Step` row by its caller on admitted labels. The installed row
(`HoareLoop3StepCells.step_rows`), consumed on any family of admitted labels through
`HoareLoop3A2PhysicalFamily.row_on_superposition`, gives the output classical on the saved slot
(`step_classical`) and, on each saved reading, a half-weight family of the closed-form output labels `stepOut`
with the closed-form phase `stepPh`, the step's own record band forgotten (`step_pair`). `step_rest` shows
that the step's local record band is exactly what its `ensures` leaves unnamed.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop3A2Family (row Index context)
open HoareLoop3A2PostFamily (output phase target)
open HoareModAddBackDelta (reading reading_values)
open HoareModAddBackChain (wrap result)
open HoareLoop3StepCells (Geo geo)
open HoareUnloop3StepCells (accW)
open HoareLoop3LookupContract (StepLayout)
open ReadoutGraphSupport (Meets)
open ResourceProof (gDefs)

/-- The step's family index of an admitted label. -/
def canon (V : String → Nat) (f : Nat → Bool) : Index :=
  HoareLoop3A2PhysicalFamily.canonical V f 0 (dlogWin V f) (resWin V f) (accW V f)

/-- The values the step's parsed ensures sees at a saved reading and a family index. -/
def outVals (V : String → Nat) (m : Nat) (f : Nat → Bool) : String → Nat :=
  HoareLoop3A2Contexts.values (HoareModAddBackDelta.values V m) (canon V f)

theorem outVals_ne (V : String → Nat) (m : Nat) (f : Nat → Bool) (s : String)
    (h1 : s ≠ "z") (h2 : s ≠ "addr") (h3 : s ≠ "x") (h4 : s ≠ "y") (h5 : s ≠ "b")
    (h6 : s ≠ "m") : outVals V m f s = V s := by
  unfold outVals HoareLoop3A2Contexts.values HoareModAddBackDelta.values
  split <;> simp_all

theorem outCtx_values (cs : Ctx) (V : String → Nat) (hv : ∀ s, cs.lookupVar s = (V s : ℂ))
    (a : Nat → ℂ) (m : Nat) (f : Nat → Bool) :
    ∀ s, (context (reading cs a m) (canon V f)).lookupVar s = (outVals V m f s : ℂ) :=
  HoareLoop3A2Contexts.context_values _ _ _ (reading_values cs V a m hv)

theorem outCtx_arr (cs : Ctx) (a : Nat → ℂ) (m : Nat) (p : Index) (n : Nat) :
    (context (reading cs a m) p).lookupArr "Tanf" n = cs.lookupArr "Tanf" n := by
  simp [context, reading, Ctx.withVar, Ctx.lookupArr]

section step
variable (Q : Nat) (aenv : ArrEnv) (cs : Ctx) (V : String → Nat)
  (hv : ∀ s, cs.lookupVar s = (V s : ℂ))
  (ht : ∀ n, cs.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hr : cs.recBase = V "top")
  (hreq : SProp'.holds gDefs (HoareLoop3StepValue.fuel Q V) cs row.requires)
include hv ht hr hreq

/-- The step's parsed row on any family of admitted labels. -/
theorem step_post {I : Type} (S : Finset I) (a : I → ℂ) (lab : I → Nat → Bool)
    (hlab : ∀ i ∈ S, Meets (stepCells V) (lab i)) :
    HoareLoop3A2CoherentParentCall.post (HoareLoop3StepValue.fuel Q V) cs V S a
      (fun i ↦ canon V (lab i))
      (c_eval (HoareLoop3A2Lowering.command V aenv) (superOf (V "dim") S a lab)) :=
  HoareLoop3A2PhysicalFamily.row_on_superposition _ cs V hv hreq hr S a lab (fun _ ↦ 0)
    (fun i ↦ dlogWin V (lab i)) (fun i ↦ resWin V (lab i)) (fun i ↦ accW V (lab i))
    (fun _ _ ↦ Nat.two_pow_pos _) (fun _ _ ↦ bitWord_lt _ _) (fun _ _ ↦ bitWord_lt _ _)
    (fun _ _ ↦ bitWord_lt _ _) (fun i hi ↦ state_of_cells V (lab i) (hlab i hi))
    (HoareLoop3A2Lowering.command V aenv)
    (HoareLoop3StepCells.step_rows Q aenv cs V hv ht hr) _ rfl

/-- A rail-1 cell of the output state cells. -/
theorem rail1_in_state (x y a b i : Nat) (hi : i < V "ell" + 1) :
    (V "helpBase" + (3 * i + 1), b.testBit i) ∈ HoareLoop3State.state V false x y a b := by
  apply List.mem_append_left
  simp only [HoareLoop3State.data, HoareModAddBackPlacement.output,
    HoareModAddBackPlacement.data, HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells,
    HoareAddNoCarry.rail, List.mem_cons, List.mem_map, List.mem_append, List.mem_range]
  right
  exact ⟨(3 * i + 1, b.testBit i), Or.inl (Or.inr ⟨i, hi, rfl⟩), rfl⟩

/-- The parsed output label at a saved reading is the closed-form `stepOut`. -/
theorem out_label (a : Nat → ℂ) (m : Nat) (f : Nat → Bool) (hf : Meets (stepCells V) f)
    (q : Nat) (hq : q < V "dim") :
    basisOf gDefs (HoareLoop3StepValue.fuel Q V) (context (reading cs a m) (canon V f)) output
      (fun _ ↦ false) q = stepOut V aenv m f q := by
  have hlay := HoareLoop3A2Condition.layout_of_requires _ cs V hv hreq
  have g := geo V hlay
  set c' := context (reading cs a m) (canon V f) with hc'
  have hv' := outCtx_values cs V hv a m f
  have ht' (n : Nat) : c'.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ) := by
    rw [hc', outCtx_arr]; exact ht n
  have e (s : String) (h1 : s ≠ "z") (h2 : s ≠ "addr") (h3 : s ≠ "x") (h4 : s ≠ "y")
      (h5 : s ≠ "b") (h6 : s ≠ "m") := outVals_ne V m f s h1 h2 h3 h4 h5 h6
  have e3 := e "w3" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have eL := e "ell" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have eM := e "modulus" (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have eT := e "tOff" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have eR := e "rslot" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have eC := e "cb" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have eD := e "dim" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfuel : HoareLoop3StepValue.fuel Q (outVals V m f) = HoareLoop3StepValue.fuel Q V := by
    simp only [HoareLoop3StepValue.fuel, e3, eL]
  have hres := HoareLoop3A2ValueBridge.result_value Q c' (outVals V m f) hv' aenv ht'
  rw [hfuel] at hres
  have hw : HoareAnfMiddleConsume.word (HoareLoop3A2Lowering.values (outVals V m f)) 0 aenv
      (HoareLoop3Address.copied (outVals V m f) (outVals V m f "x") (outVals V m f "y")
        (outVals V m f "addr")) (outVals V m f "b") = stepWord V aenv f := by
    unfold stepWord
    rw [HoareLoop3StepCells.word_eq, HoareLoop3StepCells.word_eq]
    simp only [HoareUnloop3StepCells.anf1, HoareLoop3Address.copied, e3, eL, eT]
    rfl
  have hRes : SExpr.evalF gDefs (HoareLoop3StepValue.fuel Q V) c'
      HoareLoop3StepValue.resultExpr = ((stepRes V aenv f : Nat) : ℂ) := by
    rw [hres, hw, eL, eM]
    rfl
  have hlayM : StepLayout (HoareModAddBackDelta.values V m) := by
    rcases hlay with ⟨⟨⟨hw1, hsep, hfit⟩, hwork, hrec, hslot1⟩, hk, hd, ha, hp, hx, hy⟩
    exact ⟨⟨⟨hw1, hsep, hfit⟩, hwork, hrec, hslot1⟩, hk, hd, ha, hp, hx, hy⟩
  have hlay' : StepLayout (outVals V m f) := HoareLoop3A2Contexts.layout _ _ hlayM
  have hrc : HoareLoop3State.recordCount (outVals V m f) = HoareLoop3State.recordCount V := by
    simp only [HoareLoop3State.recordCount, e3, eL]
  have hslot := g.slot; have := g.help_addr; have := g.addr_pp
  have := g.pp_cb; have := Nat.two_pow_pos (2 * V "w3")
  have hback := g.back_eq; have hpg := g.pow_gt
  have hrcdef : HoareLoop3State.recordCount V = 2 ^ (2 * V "w3") - 2 * V "w3" + 3 * V "ell" :=
    rfl
  have hrcV := HoareLoop3State.record_end V
  have hnr : ¬ isRail1 V q ∨ True := Or.inr trivial
  by_cases hs : outVals V m f "cb" ≤ q ∧ q < outVals V m f "cb" + HoareLoop3State.recordCount
      (outVals V m f)
  · rw [eC, hrc] at hs
    rw [HoareLoop3A2WriterAction.basis_off _ _ _ HoareLoop3A2PostFamily.output_basis _ q
      (fun hq' ↦ ((HoareLoop3A2PostWriter.writer_mem _ c' _ hv' hlay' q).mp hq').2
        (by rw [eC, hrc]; exact hs))]
    unfold stepOut
    rw [ite_eq_right (by omega), ite_eq_right (by unfold isRail1; omega)]
    symm
    apply mem_stepCells_of V f hf (q, false)
    right; right
    simp only [HoareLoop3State.records, List.mem_append, mem_zeroBandCells, List.mem_singleton]
    left
    exact ⟨q - V "cb", by omega, by simp; omega⟩
  · have hcells : ∀ p ∈ writerCells gDefs (HoareLoop3StepValue.fuel Q V) c'
        (HoareLoop3StepWriters.common HoareLoop3StepValue.resultExpr),
        stepOut V aenv m f p.1 = p.2 := by
      intro p hp
      have hp' := (HoareLoop3StepWriters.common_mem _ c' (outVals V m f) hv' _ _ hRes p).mp hp
      exact out_meets V g aenv m f hf p hp'
    rw [HoareLoop3A2WriterAction.output_action _ c' _ hv' (stepOut V aenv m f) hcells q
      (by rw [eD]; exact hq) hs, eR]
    by_cases hq1 : q = V "rslot"
    · rw [ite_eq_left hq1]
      unfold stepOut
      rw [ite_eq_left hq1]
      rfl
    rw [ite_eq_right hq1]
    split_ifs with hw'
    · rfl
    · unfold stepOut
      rw [ite_eq_right hq1, ite_eq_right]
      · show (bitWord f (V "dim")).testBit q = f q
        exact testBit_bitWord f _ q hq
      · intro hr1
        apply hw'
        obtain ⟨h1, h2, h3⟩ := hr1
        obtain ⟨i, hi, hqi⟩ : ∃ i, i < V "ell" + 1 ∧ q = V "helpBase" + (3 * i + 1) :=
          ⟨(q - V "helpBase") / 3, by omega, by omega⟩
        have hmem := (HoareLoop3StepWriters.common_mem _ c' (outVals V m f) hv' _ _ hRes
          (V "helpBase" + (3 * i + 1), (stepRes V aenv f).testBit i)).mpr
            (rail1_in_state Q aenv cs V hv ht hr hreq _ _ _ _ i hi)
        rw [← writerCells_map_fst gDefs _ c' _ rfl, hqi]
        exact List.mem_map.mpr ⟨_, hmem, rfl⟩

end step

/-- The step's word does not see the family and reading variables. -/
theorem word_congr (v v' : String → Nat) (h3 : v' "w3" = v "w3") (hL : v' "ell" = v "ell")
    (hT : v' "tOff" = v "tOff") (aenv : ArrEnv) (x y a b : Nat) :
    HoareAnfMiddleConsume.word (HoareLoop3A2Lowering.values v') 0 aenv
        (HoareLoop3Address.copied v' x y a) b =
      HoareAnfMiddleConsume.word (HoareLoop3A2Lowering.values v) 0 aenv
        (HoareLoop3Address.copied v x y a) b := by
  rw [HoareLoop3StepCells.word_eq, HoareLoop3StepCells.word_eq]
  simp only [HoareUnloop3StepCells.anf1, HoareLoop3Address.copied, h3, hL, hT]

/-- Half a family is the family at amplitudes scaled by `√(1/2)`. -/
theorem half_superOf {ι : Type} (dim : Nat) (S : Finset ι) (a : ι → ℂ)
    (F : ι → Nat → Bool) :
    (1 / 2 : ℂ) • superOf dim S a F =
      superOf dim S (fun i ↦ a i * (Real.sqrt (1 / 2) : ℂ)) F := by
  unfold superOf
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [smul_smul]
  congr 1
  have hs : (Real.sqrt (1 / 2) : ℂ) * star (Real.sqrt (1 / 2) : ℂ) = 1 / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  rw [star_mul', ← hs]
  ring

/-- The step's branch amplitude of a label: `√(1/2)` times its saved-sign phase. -/
noncomputable def stepPhi (V : String → Nat) (aenv : ArrEnv) (m : Nat) (f : Nat → Bool) : ℂ :=
  (Real.sqrt (1 / 2) : ℂ) * stepPh V aenv m f

section pairs
variable (Q : Nat) (aenv : ArrEnv) (cs : Ctx) (V : String → Nat)
  (hv : ∀ s, cs.lookupVar s = (V s : ℂ))
  (ht : ∀ n, cs.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hr : cs.recBase = V "top")
  (hreq : SProp'.holds gDefs (HoareLoop3StepValue.fuel Q V) cs row.requires)
include hv ht hr hreq

/-- The step's local record band is exactly what its `ensures` leaves unnamed. -/
theorem step_rest (a : Nat → ℂ) (m : Nat) :
    restWires (V "dim") (Ket.wires gDefs (HoareLoop3StepValue.fuel Q V) (reading cs a m) target) =
      HoareLoop3StepCells.band V := by
  have hlay := HoareLoop3A2Condition.layout_of_requires _ cs V hv hreq
  have hlayM : StepLayout (HoareModAddBackDelta.values V m) := by
    rcases hlay with ⟨⟨⟨hw1, hsep, hfit⟩, hwork, hrec, hslot1⟩, hk, hd, ha, hp, hx, hy⟩
    exact ⟨⟨⟨hw1, hsep, hfit⟩, hwork, hrec, hslot1⟩, hk, hd, ha, hp, hx, hy⟩
  have g := geo V hlay
  have hvm := reading_values cs V a m hv
  have hbm : HoareLoop3StepCells.band (HoareModAddBackDelta.values V m) =
      HoareLoop3StepCells.band V := by
    simp [HoareLoop3StepCells.band, HoareLoop3State.recordCount, HoareModAddBackDelta.values]
  rw [← hbm]
  apply HoareUnloop3StepCells.restWires_eq_recs
  · have := HoareLoop3StepCells.recordCount_eq V g; have := g.slot; have := g.slot_dim
    simp only [HoareLoop3State.recordCount, HoareModAddBackDelta.values] at *
    simp only [show ("dim" = "m") = False by decide, show ("cb" = "m") = False by decide,
      show ("w3" = "m") = False by decide, show ("ell" = "m") = False by decide, ite_false]
    omega
  · intro w hw
    have ho := HoareLoop3A2Footprint.output_rest (HoareLoop3StepValue.fuel Q V) (reading cs a m)
      _ hvm hlayM w
    simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq] at ho
    constructor
    · intro hn; exact ho.mp ⟨hw, hn⟩
    · intro hb; exact (ho.mpr hb).2

/-- The parsed phase at a saved reading is the closed-form `stepPh`. -/
theorem out_phase (a : Nat → ℂ) (m : Nat) (f : Nat → Bool) :
    SExpr.evalF gDefs (HoareLoop3StepValue.fuel Q V) (context (reading cs a m) (canon V f))
      phase = stepPh V aenv m f := by
  have ht' (n : Nat) : (reading cs a m).lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ) := ht n
  have hp := HoareLoop3A2ValueBridge.family_phase Q (reading cs a m) _
    (reading_values cs V a m hv) aenv ht' (canon V f)
  rw [HoareLoop3StepCells.fuel_reading] at hp
  rw [hp]
  unfold stepPh stepWord
  have hm : HoareModAddBackDelta.values V m "m" = m := by simp [HoareModAddBackDelta.values]
  have hL : HoareModAddBackDelta.values V m "ell" = V "ell" := by
    simp [HoareModAddBackDelta.values]
  rw [hm, hL, word_congr V _ (by simp [HoareModAddBackDelta.values])
    (by simp [HoareModAddBackDelta.values]) (by simp [HoareModAddBackDelta.values])]
  rfl

/-- The step at an admitted pair is classical on its saved slot. -/
theorem step_classical (f g : Nat → Bool) (hf : Meets (stepCells V) f)
    (hg : Meets (stepCells V) g) :
    ClassicalOnWires (V "dim") (strideWires (V "rslot") 1 1)
      (c_eval (HoareLoop3A2Lowering.command V aenv) (outerOf (V "dim") f g)) := by
  set ws := strideWires (V "rslot") 1 1 with hws
  let D : DensityMat (V "dim") →ₗ[ℂ] DensityMat (V "dim") :=
    (LinearMap.id - ∑ m : Fin (2 ^ ws.length), branchLin (V "dim") ws m.val).comp
      (ReadoutGraphSupport.evalLin (HoareLoop3A2Lowering.command V aenv))
  have hp := ReadoutGraphSupport.pair_of_two_family D 0 f g id id (fun _ ↦ 1) (fun b ↦ by
    have hpost := step_post Q aenv cs V hv ht hr hreq Finset.univ b
      (fun z ↦ if z then g else f) (fun z _ ↦ by cases z <;> simpa)
    have hc := (classicalOnWires_stride (V "dim") (V "rslot") 1 _).mpr hpost.1
    simp only [LinearMap.zero_apply]
    change c_eval _ _ - (∑ m : Fin (2 ^ ws.length), branchLin (V "dim") ws m.val) _ = 0
    rw [LinearMap.coeFn_sum, Finset.sum_apply]
    change _ - ∑ m : Fin (2 ^ ws.length), keyBranch (V "dim") ws m.val _ = 0
    rw [sub_eq_zero]
    exact hc)
  simp only [LinearMap.zero_apply] at hp
  change c_eval _ _ - (∑ m : Fin (2 ^ ws.length), branchLin (V "dim") ws m.val) _ = 0 at hp
  rw [LinearMap.coeFn_sum, Finset.sum_apply, sub_eq_zero] at hp
  exact hp

/-- The step's branch rows at an admitted pair, its local record band forgotten. -/
theorem step_pair (k : Nat) (hk : k < 2) (f g : Nat → Bool) (hf : Meets (stepCells V) f)
    (hg : Meets (stepCells V) g) :
    forgetRest (V "dim") (HoareLoop3StepCells.band V)
      (keyBranch (V "dim") (strideWires (V "rslot") 1 1) k
        (c_eval (HoareLoop3A2Lowering.command V aenv) (outerOf (V "dim") f g))) =
    forgetRest (V "dim") (HoareLoop3StepCells.band V)
      ((stepPhi V aenv k f * star (stepPhi V aenv k g)) •
        outerOf (V "dim") (stepOut V aenv k f) (stepOut V aenv k g)) := by
  set ws := strideWires (V "rslot") 1 1 with hws
  let R : DensityMat (V "dim") →ₗ[ℂ] DensityMat (V "dim") :=
    ReadoutGraphSupport.evalLin (resetChain (V "dim") (HoareLoop3StepCells.band V))
  let L : DensityMat (V "dim") →ₗ[ℂ] DensityMat (V "dim") :=
    R.comp ((branchLin (V "dim") ws k).comp
      (ReadoutGraphSupport.evalLin (HoareLoop3A2Lowering.command V aenv)))
  have hp := ReadoutGraphSupport.pair_of_two_family L R f g id (stepOut V aenv k)
    (stepPhi V aenv k) (fun b ↦ by
      have hlab : ∀ z ∈ (Finset.univ : Finset Bool), Meets (stepCells V)
          ((fun z ↦ if z then g else f) z) := fun z _ ↦ by cases z <;> simpa
      have hpost := step_post Q aenv cs V hv ht hr hreq Finset.univ b
        (fun z ↦ if z then g else f) hlab
      have h2 := hpost.2 ⟨k, by simpa using! hk⟩
      rw [step_rest Q aenv cs V hv ht hr hreq] at h2
      change forgetRest (V "dim") (HoareLoop3StepCells.band V) (keyBranch (V "dim") ws k
        (c_eval _ (superOf (V "dim") Finset.univ b (fun z ↦ if z then g else f)))) = _
      change forgetRest (V "dim") (HoareLoop3StepCells.band V) (keyBranch (V "dim") ws k _) = _
        at h2
      rw [h2, half_superOf]
      congr 1
      apply HoareUnloop3Coherent.superOf_congr2
      · intro z hz
        rw [out_phase Q aenv cs V hv ht hr hreq]
        unfold stepPhi
        ring
      · intro z hz q hq
        exact out_label Q aenv cs V hv ht hr hreq _ k _ (hlab z hz) q hq)
  exact hp

end pairs

#verify_clean step_post
#verify_clean out_label
#verify_clean step_rest
#verify_clean out_phase
#verify_clean step_classical
#verify_clean step_pair

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
