import FormalRV.Compile.Injection.InjectionRecordInstrument

/-!
# Selected-data instruments for the injection capsules

This module proves exact selected-data instruments for the actual injection capsules: `quarter`, `tail`,
`gate`, `guard`, `corrected_prefix` and `complete` treat the capsule's parts, and `correct` proves that the
whole observed capsule equals the ideal instrument `InjectionRecordInstrument.ideal`. The output list includes
all branch weights, all record writes and the records preserved on skipped branches.
-/

namespace FormalRV.Compile.SelectedTCorrectness

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PauliRotation
open FormalRV.QParamSpecPPM.Junk Instrument QuarterRotEncapsulation
open ObservedPreparationExecution CanonicalSourceExecution CanonicalDataDiscard

variable {source width : Nat} {H : Type*} [Fintype H] [DecidableEq H]
variable {ports : Fin source → Fin width}

theorem quarter (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : Nat) (state : State (Density (Fin (2 ^ width)))) :
    (CanonicalTComposition.quarterOutputs c (dataCapacity + destination) negative
      (product width (SelectedDataAction.words ports axis)) first second state).map (observe data) =
      InjectionRecordInstrument.quarter negative (product source (SelectedDataAction.words id axis))
        first second (observe data state) := by
  simp only [CanonicalTComposition.quarterOutputs, InjectionRecordInstrument.quarter,
    InjectionRecordInstrument.weighted, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro a _
  apply List.map_congr_left
  intro b _
  exact congrArg₂ State.mk
    (SelectedQuarterInstrument.output_compatible data injective axis hd dataCapacity destination
      outside c hc negative first second state a b) rfl

theorem tail (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis)
    (dataCapacity positiveDestination negativeDestination : Nat)
    (repair : Bool) (outsideB : ∀ i, (ports i).val ≠ dataCapacity + positiveDestination)
    (outsideC : repair = true → ∀ i, (ports i).val ≠ dataCapacity + negativeDestination)
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hb : CanonicalPreparation.carrier dataCapacity width .yState positiveDestination = some
      positive)
    (hc : repair = true →
      CanonicalPreparation.carrier dataCapacity width .yState negativeDestination = some negative)
    (state : State (Density (Fin (2 ^ width)))) :
    (CanonicalTComposition.tailOutputs positive negative (dataCapacity + positiveDestination)
      (dataCapacity + negativeDestination) repair
      (product width (SelectedDataAction.words ports axis)) state).map (observe data) =
      InjectionRecordInstrument.tail repair (product source (SelectedDataAction.words id axis))
        (observe data state) := by
  have hpos := quarter data injective axis hd dataCapacity positiveDestination outsideB
    positive hb false 2 3
  have records : (observe data state).records .m 0 = state.records .m 0 := rfl
  cases repair with
  | false =>
    simp only [CanonicalTComposition.tailOutputs, InjectionRecordInstrument.tail, records,
      Bool.false_eq_true, ↓reduceIte, List.flatMap_singleton']
    cases hm : state.records .m 0
    · rfl
    · exact hpos state
  | true =>
    have hneg := quarter data injective axis hd dataCapacity negativeDestination (outsideC rfl)
      negative (hc rfl) true 4 5
    have post (xs : List (State (Density (Fin (2 ^ width))))) :
        (xs.flatMap (CanonicalTComposition.quarterOutputs negative
          (dataCapacity + negativeDestination) true
          (product width (SelectedDataAction.words ports axis)) 4 5)).map (observe data) =
          (xs.map (observe data)).flatMap
            (InjectionRecordInstrument.quarter true
              (product source (SelectedDataAction.words id axis)) 4 5) := by
      simp only [List.map_flatMap, hneg, List.flatMap_map]
    simp only [CanonicalTComposition.tailOutputs, ↓reduceIte, post,
      InjectionRecordInstrument.tail, records]
    cases hm : state.records .m 0
    · rfl
    · simpa only [↓reduceIte] using! congrArg
        (List.flatMap (InjectionRecordInstrument.quarter true
          (product source (SelectedDataAction.words id axis)) 4 5)) (hpos state)

theorem gate (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (θ : ℝ) (state : State (Density (Fin (2 ^ width)))) :
    observe data (ExternalInjectionBranches.gate
      (rotOf θ (product width (SelectedDataAction.words ports axis))) state) =
      ExternalInjectionBranches.gate (rotOf θ (product source (SelectedDataAction.words id axis)))
        (observe data state) :=
  congrArg₂ State.mk (SelectedDataAction.rotation_quantum data injective axis θ state.quantum) rfl

theorem guard (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (θ : ℝ) (state : State (Density (Fin (2 ^ width)))) :
    observe data (ExternalInjectionBranches.guard (.m, 0)
      (rotOf θ (product width (SelectedDataAction.words ports axis))) state) =
      ExternalInjectionBranches.guard (.m, 0)
        (rotOf θ (product source (SelectedDataAction.words id axis))) (observe data state) := by
  cases hs : state.records .m 0
  · simp [ExternalInjectionBranches.guard, observe, hs]
  · simpa only [ExternalInjectionBranches.guard, observe, hs, ↓reduceIte] using!
      gate data injective axis θ state

theorem corrected_prefix (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (repair : Bool) (state : State (Density (Fin (2 ^ width)))) (a b : Bool) :
    let C := product width (SelectedDataAction.words ports axis)
    let branchState := ExternalInjectionBranches.branch
      (C * pad_u width (width - (dataCapacity + destination) - 1) σz)
      (pad_u width (width - (dataCapacity + destination) - 1) σx) C (.m, 0) (.m, 1)
      { state with quantum := c.carrier.targetChannel state.quantum } a b
    InjectionRecordInstrument.corrected repair
      (product source (SelectedDataAction.words id axis)) (observe data branchState) =
      InjectionRecordInstrument.idealPrefix repair (product source (SelectedDataAction.words id
        axis))
        (observe data state) a b := by
  dsimp only
  let branchState := ExternalInjectionBranches.branch
    (product width (SelectedDataAction.words ports axis) *
      pad_u width (width - (dataCapacity + destination) - 1) σz)
    (pad_u width (width - (dataCapacity + destination) - 1) σx)
    (product width (SelectedDataAction.words ports axis)) (.m, 0) (.m, 1)
    { state with quantum := c.carrier.targetChannel state.quantum } a b
  have ht := t_prefix_compatible data injective dataCapacity destination outside
    (SelectedDataAction.words ports axis) (SelectedQuarterInstrument.bounds axis)
    (SelectedQuarterInstrument.compatible injective axis hd)
    (SelectedQuarterInstrument.fresh axis _ outside) c hc (.m, 0) (.m, 1) (by decide)
    state.records a b state.quantum
  dsimp only at ht
  rw [SelectedDataAction.rotation_quantum data injective axis] at ht
  have hg := congrArg State.quantum (guard data injective axis (Real.pi / 4) branchState)
  have correctedQuantum := hg.symm.trans ht
  have hq :
      (InjectionRecordInstrument.corrected repair (product source (SelectedDataAction.words id
        axis))
        (observe data branchState)).quantum =
      (InjectionRecordInstrument.idealPrefix repair (product source (SelectedDataAction.words id
        axis))
        (observe data state) a b).quantum := by
    cases repair with
    | false => exact correctedQuantum
    | true =>
      change conjBy (rotOf (-(Real.pi / 4)) (product source (SelectedDataAction.words id axis)))
        (ExternalInjectionBranches.guard (.m, 0)
          (rotOf (Real.pi / 4) (product source (SelectedDataAction.words id axis)))
          (observe data branchState)).quantum = _
      rw [correctedQuantum]
      have hs (U : Density (Fin (2 ^ source))) (ρ : Density (Fin (2 ^ source))) :
          conjBy U ((1 / 4 : ℂ) • ρ) = (1 / 4 : ℂ) • conjBy U ρ := by
        simp only [conjBy, Matrix.mul_smul, Matrix.smul_mul]
      rw [hs, ← conjBy_mul, TInjectionAlgebra.negative_eighth_repair
        (CanonicalCompatibleAxes.square source (SelectedDataAction.words id axis)
          (SelectedQuarterInstrument.bounds axis)
          (SelectedQuarterInstrument.compatible Function.injective_id axis hd))]
      rfl
  have hr :
      (InjectionRecordInstrument.corrected repair (product source (SelectedDataAction.words id
        axis))
        (observe data branchState)).records =
      (InjectionRecordInstrument.idealPrefix repair (product source (SelectedDataAction.words id
        axis))
        (observe data state) a b).records := by
    cases repair <;> cases a <;> cases b <;>
      simp [InjectionRecordInstrument.corrected, InjectionRecordInstrument.idealPrefix, observe,
        ExternalInjectionBranches.guard, ExternalInjectionBranches.gate, branchState,
        ExternalInjectionBranches.branch, measuredState, State.write]
  exact congrArg₂ State.mk hq hr

theorem complete (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis) (dataCapacity tDestination positiveDestination
      negativeDestination : Nat) (repair : Bool)
    (outsideT : ∀ i, (ports i).val ≠ dataCapacity + tDestination)
    (outsideB : ∀ i, (ports i).val ≠ dataCapacity + positiveDestination)
    (outsideC : repair = true → ∀ i, (ports i).val ≠ dataCapacity + negativeDestination)
    (carrierT : LogicalCarrier (Fin (2 ^ width)) .tState)
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (ha : CanonicalPreparation.carrier dataCapacity width .tState tDestination = some carrierT)
    (hb : CanonicalPreparation.carrier dataCapacity width .yState positiveDestination =
      some positive)
    (hc : repair = true →
      CanonicalPreparation.carrier dataCapacity width .yState negativeDestination = some negative)
    (state : State (Density (Fin (2 ^ width)))) :
    let C := product width (SelectedDataAction.words ports axis)
    (( [false, true].flatMap fun a ↦ [false, true].map fun b ↦
      ExternalInjectionBranches.branch
        (C * pad_u width (width - (dataCapacity + tDestination) - 1) σz)
        (pad_u width (width - (dataCapacity + tDestination) - 1) σx) C (.m, 0) (.m, 1)
        { state with quantum := carrierT.carrier.targetChannel state.quantum } a b).flatMap
        (CanonicalTComposition.tailOutputs positive negative (dataCapacity + positiveDestination)
          (dataCapacity + negativeDestination) repair C)).map (observe data) =
      InjectionRecordInstrument.ideal repair (product source (SelectedDataAction.words id axis))
        (observe data state) := by
  dsimp only
  simp only [List.map_flatMap, List.flatMap_assoc, List.flatMap_map,
    InjectionRecordInstrument.ideal]
  apply List.flatMap_congr
  intro a _
  apply List.flatMap_congr
  intro b _
  rw [tail data injective axis hd dataCapacity positiveDestination negativeDestination repair
    outsideB outsideC positive negative hb hc, InjectionRecordInstrument.tail_weights,
    corrected_prefix data injective axis hd dataCapacity tDestination outsideT carrierT ha]

theorem correct (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis) (dataCapacity : Nat) (ctx : Context)
    (a b c : FormalRV.Shor.Program.GateLang.GExpr) (r : RotSym)
    (resolved : sourceWords dataCapacity width ctx r.axis =
      some (SelectedDataAction.words ports axis))
    (outsideT : ∀ i, (ports i).val ≠ dataCapacity + ctx.index a)
    (outsideB : ∀ i, (ports i).val ≠ dataCapacity + ctx.index b)
    (outsideC : r.neg = true → ∀ i, (ports i).val ≠ dataCapacity + ctx.index c)
    (carrierT : LogicalCarrier (Fin (2 ^ width)) .tState)
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (ha : CanonicalPreparation.carrier dataCapacity width .tState (ctx.index a) = some carrierT)
    (hb : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index b) = some positive)
    (hc : r.neg = true →
      CanonicalPreparation.carrier dataCapacity width .yState (ctx.index c) = some negative)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    (eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
      (injectTRot a b c r) state).map (List.map (observe data)) =
      .ok (InjectionRecordInstrument.ideal r.neg
        (product source (SelectedDataAction.words id axis)) (observe data state)) := by
  rw [CanonicalTComposition.correct_compatible dataCapacity width ctx a b c r
    (SelectedDataAction.words ports axis) resolved (SelectedQuarterInstrument.bounds axis)
    (SelectedQuarterInstrument.compatible injective axis hd)
    (SelectedQuarterInstrument.fresh axis _ outsideB)
    (fun hn ↦ SelectedQuarterInstrument.fresh axis _ (outsideC hn))
    carrierT positive negative ha hb hc gadgets fuel state]
  exact congrArg Except.ok (complete data injective axis hd dataCapacity (ctx.index a)
    (ctx.index b) (ctx.index c) r.neg outsideT outsideB outsideC carrierT positive negative
    ha hb hc state)

#verify_clean complete
#verify_clean correct
#verify_clean quarter
#verify_clean tail
#verify_clean gate
#verify_clean guard
#verify_clean corrected_prefix

end FormalRV.Compile.SelectedTCorrectness
