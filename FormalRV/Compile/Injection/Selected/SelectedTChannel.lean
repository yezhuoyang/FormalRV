import FormalRV.Compile.Injection.Selected.SelectedQuarterInstrument

/-!
# Conditional T correction observed on selected data

This module observes the complete conditional correction and negative repair only on selected data, with
`total` summing the observed branch list. `post_quarter`, `conditional`, `tail` and `prefix_total` give the
observed channel after each stage of the capsule, each with a version for compatible source axes
(`post_quarter_compatible`, `conditional_compatible`, `tail_compatible`, `prefix_total_compatible`). The
branch lists are those of the actual capsule instrument, and no interpreter reassociation is used.
-/

namespace FormalRV.Compile.SelectedTChannel

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PauliRotation
open FormalRV.QParamSpecPPM.Junk Instrument QuarterRotEncapsulation
open ObservedPreparationExecution CanonicalSourceExecution CanonicalDataDiscard
open CanonicalTComposition

variable {source width : Nat} {H : Type*} [Fintype H] [DecidableEq H]
variable {ports : Fin source → Fin width}

noncomputable def total (data : WireObservationChart.Certificate ports H)
    (states : List (State (Density (Fin (2 ^ width))))) : Density (Fin (2 ^ source)) :=
  (states.map fun s ↦ quantum data s.quantum).sum

omit [DecidableEq H] in
theorem total_flatMap (data : WireObservationChart.Certificate ports H)
    (states : List (State (Density (Fin (2 ^ width)))))
    (next : State (Density (Fin (2 ^ width))) → List (State (Density (Fin (2 ^ width))))) :
    total data (states.flatMap next) = (states.map fun s ↦ total data (next s)).sum := by
  induction states with
  | nil => simp [total]
  | cons s ss ih => simpa [total, List.sum_append] using! congrArg (total data (next s) + ·) ih

theorem conj_sum {n : Nat} (U : Density (Fin (2 ^ n))) (ρs : List (Density (Fin (2 ^ n)))) :
    (ρs.map (conjBy U)).sum = conjBy U ρs.sum := by
  induction ρs with
  | nil => simp [conjBy]
  | cons ρ ρs ih => simp [ih, conjBy, Matrix.mul_add, Matrix.add_mul]

theorem post_quarter_compatible (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : Nat) (states : List (State (Density (Fin (2 ^ width))))) :
    total data (states.flatMap (quarterOutputs c (dataCapacity + destination) negative
      (product width (SelectedDataAction.words ports axis)) first second)) =
      conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4)
        (product source (SelectedDataAction.words id axis))) (total data states) := by
  rw [total_flatMap]
  simp only [total, SelectedQuarterInstrument.sum_compatible data injective axis hd dataCapacity
    destination
    outside c hc negative first second]
  simpa only [List.map_map, Function.comp_def] using!
    conj_sum (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4)
      (product source (SelectedDataAction.words id axis)))
      (states.map fun s ↦ quantum data s.quantum)

theorem post_quarter (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : (axis.map Prod.snd).Nodup) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : Nat) (states : List (State (Density (Fin (2 ^ width))))) :
    total data (states.flatMap (quarterOutputs c (dataCapacity + destination) negative
      (product width (SelectedDataAction.words ports axis)) first second)) =
      conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4)
        (product source (SelectedDataAction.words id axis))) (total data states) := by
  exact post_quarter_compatible data injective axis (CanonicalCompatibleAxes.of_distinct hd)
    dataCapacity destination outside c hc negative first second states

theorem conditional_compatible (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (state : State (Density (Fin (2 ^ width)))) :
    total data (if state.records .m 0 then quarterOutputs c (dataCapacity + destination) false
      (product width (SelectedDataAction.words ports axis)) 2 3 state else [state]) =
      quantum data (ExternalInjectionBranches.guard (.m, 0)
        (rotOf (Real.pi / 4) (product width (SelectedDataAction.words ports axis)))
          state).quantum := by
  cases hs : state.records .m 0
  · simp [hs, total, ExternalInjectionBranches.guard]
  · simp only [↓reduceIte]
    rw [show total data (quarterOutputs c (dataCapacity + destination) false
        (product width (SelectedDataAction.words ports axis)) 2 3 state) = _ from
      SelectedQuarterInstrument.sum_compatible data injective axis hd dataCapacity destination
        outside c hc
        false 2 3 state]
    simpa [ExternalInjectionBranches.guard, ExternalInjectionBranches.gate, hs, conjBy] using!
      (SelectedDataAction.rotation_quantum data injective axis (Real.pi / 4) state.quantum).symm

theorem conditional (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : (axis.map Prod.snd).Nodup) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (state : State (Density (Fin (2 ^ width)))) :
    total data (if state.records .m 0 then quarterOutputs c (dataCapacity + destination) false
      (product width (SelectedDataAction.words ports axis)) 2 3 state else [state]) =
      quantum data (ExternalInjectionBranches.guard (.m, 0)
        (rotOf (Real.pi / 4) (product width (SelectedDataAction.words ports axis)))
          state).quantum := by
  exact conditional_compatible data injective axis (CanonicalCompatibleAxes.of_distinct hd)
    dataCapacity destination outside c hc state

theorem tail_compatible (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis) (dataCapacity positiveDestination
      negativeDestination : Nat)
    (repair : Bool) (outsideB : ∀ i, (ports i).val ≠ dataCapacity + positiveDestination)
    (outsideC : repair = true → ∀ i, (ports i).val ≠ dataCapacity + negativeDestination)
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hb : CanonicalPreparation.carrier dataCapacity width .yState positiveDestination =
      some positive)
    (hc : repair = true →
      CanonicalPreparation.carrier dataCapacity width .yState negativeDestination = some negative)
    (state : State (Density (Fin (2 ^ width)))) :
    total data (tailOutputs positive negative (dataCapacity + positiveDestination)
      (dataCapacity + negativeDestination) repair
      (product width (SelectedDataAction.words ports axis)) state) =
      let corrected := quantum data (ExternalInjectionBranches.guard (.m, 0)
        (rotOf (Real.pi / 4) (product width (SelectedDataAction.words ports axis))) state).quantum
      if repair then conjBy (rotOf (-(Real.pi / 4))
        (product source (SelectedDataAction.words id axis))) corrected else corrected := by
  cases repair with
  | false =>
    simp only [tailOutputs, Bool.false_eq_true, ↓reduceIte, List.flatMap_singleton']
    exact conditional_compatible data injective axis hd dataCapacity positiveDestination
      outsideB positive hb state
  | true =>
    simp only [tailOutputs, ↓reduceIte]
    rw [post_quarter_compatible data injective axis hd dataCapacity negativeDestination (outsideC
      rfl)
      negative (hc rfl) true 4 5, conditional_compatible data injective axis hd dataCapacity
      positiveDestination outsideB positive hb state]
    rfl

theorem tail (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : (axis.map Prod.snd).Nodup) (dataCapacity positiveDestination negativeDestination : Nat)
    (repair : Bool) (outsideB : ∀ i, (ports i).val ≠ dataCapacity + positiveDestination)
    (outsideC : repair = true → ∀ i, (ports i).val ≠ dataCapacity + negativeDestination)
    (positive negative : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hb : CanonicalPreparation.carrier dataCapacity width .yState positiveDestination =
      some positive)
    (hc : repair = true →
      CanonicalPreparation.carrier dataCapacity width .yState negativeDestination = some negative)
    (state : State (Density (Fin (2 ^ width)))) :
    total data (tailOutputs positive negative (dataCapacity + positiveDestination)
      (dataCapacity + negativeDestination) repair
      (product width (SelectedDataAction.words ports axis)) state) =
      let corrected := quantum data (ExternalInjectionBranches.guard (.m, 0)
        (rotOf (Real.pi / 4) (product width (SelectedDataAction.words ports axis))) state).quantum
      if repair then conjBy (rotOf (-(Real.pi / 4))
        (product source (SelectedDataAction.words id axis))) corrected else corrected := by
  exact tail_compatible data injective axis (CanonicalCompatibleAxes.of_distinct hd) dataCapacity
    positiveDestination negativeDestination repair outsideB outsideC positive negative hb hc state

theorem prefix_total_compatible (data : WireObservationChart.Certificate ports H)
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
    (state : State (Density (Fin (2 ^ width)))) (a b : Bool) :
    let C := product width (SelectedDataAction.words ports axis)
    let branch := ExternalInjectionBranches.branch
      (C * pad_u width (width - (dataCapacity + tDestination) - 1) σz)
      (pad_u width (width - (dataCapacity + tDestination) - 1) σx) C (.m, 0) (.m, 1)
      { state with quantum := carrierT.carrier.targetChannel state.quantum } a b
    total data (tailOutputs positive negative (dataCapacity + positiveDestination)
      (dataCapacity + negativeDestination) repair C branch) =
      (1 / 4 : ℂ) • conjBy (rotOf (if repair then -(Real.pi / 8) else Real.pi / 8)
        (product source (SelectedDataAction.words id axis))) (quantum data state.quantum) := by
  dsimp only
  rw [tail_compatible data injective axis hd dataCapacity positiveDestination negativeDestination
    repair
    outsideB outsideC positive negative hb hc]
  have he := t_prefix_compatible data injective dataCapacity tDestination outsideT
    (SelectedDataAction.words ports axis) (SelectedQuarterInstrument.bounds axis)
    (SelectedQuarterInstrument.compatible injective axis hd)
    (SelectedQuarterInstrument.fresh axis _ outsideT) carrierT ha (.m, 0) (.m, 1)
    (by decide) state.records a b state.quantum
  dsimp only at he
  rw [SelectedDataAction.rotation_quantum data injective axis] at he
  rw [he]
  cases repair with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    have hs (U : Density (Fin (2 ^ source))) (ρ : Density (Fin (2 ^ source))) :
        conjBy U ((1 / 4 : ℂ) • ρ) = (1 / 4 : ℂ) • conjBy U ρ := by
      simp only [conjBy, Matrix.mul_smul, Matrix.smul_mul]
    rw [hs, ← conjBy_mul, TInjectionAlgebra.negative_eighth_repair
      (CanonicalCompatibleAxes.square source (SelectedDataAction.words id axis)
        (SelectedQuarterInstrument.bounds axis)
        (SelectedQuarterInstrument.compatible Function.injective_id axis hd))]

theorem prefix_total (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : (axis.map Prod.snd).Nodup) (dataCapacity tDestination positiveDestination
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
    (state : State (Density (Fin (2 ^ width)))) (a b : Bool) :
    let C := product width (SelectedDataAction.words ports axis)
    let branch := ExternalInjectionBranches.branch
      (C * pad_u width (width - (dataCapacity + tDestination) - 1) σz)
      (pad_u width (width - (dataCapacity + tDestination) - 1) σx) C (.m, 0) (.m, 1)
      { state with quantum := carrierT.carrier.targetChannel state.quantum } a b
    total data (tailOutputs positive negative (dataCapacity + positiveDestination)
      (dataCapacity + negativeDestination) repair C branch) =
      (1 / 4 : ℂ) • conjBy (rotOf (if repair then -(Real.pi / 8) else Real.pi / 8)
        (product source (SelectedDataAction.words id axis))) (quantum data state.quantum) := by
  exact prefix_total_compatible data injective axis (CanonicalCompatibleAxes.of_distinct hd)
    dataCapacity tDestination positiveDestination negativeDestination repair outsideT outsideB
    outsideC carrierT positive negative ha hb hc state a b

theorem complete_compatible (data : WireObservationChart.Certificate ports H)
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
    total data (([false, true].flatMap fun a ↦ [false, true].map fun b ↦
      ExternalInjectionBranches.branch
        (C * pad_u width (width - (dataCapacity + tDestination) - 1) σz)
        (pad_u width (width - (dataCapacity + tDestination) - 1) σx) C (.m, 0) (.m, 1)
        { state with quantum := carrierT.carrier.targetChannel state.quantum } a b).flatMap
        (tailOutputs positive negative (dataCapacity + positiveDestination)
          (dataCapacity + negativeDestination) repair C)) =
      conjBy (rotOf (if repair then -(Real.pi / 8) else Real.pi / 8)
        (product source (SelectedDataAction.words id axis))) (quantum data state.quantum) := by
  dsimp only
  rw [total_flatMap]
  simp only [List.map_flatMap, List.map_map, Function.comp_def,
    prefix_total_compatible data injective axis hd dataCapacity tDestination positiveDestination
      negativeDestination repair outsideT outsideB outsideC carrierT positive negative
      ha hb hc state]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.sum_cons, List.sum_nil]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem complete (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : (axis.map Prod.snd).Nodup) (dataCapacity tDestination positiveDestination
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
    total data (([false, true].flatMap fun a ↦ [false, true].map fun b ↦
      ExternalInjectionBranches.branch
        (C * pad_u width (width - (dataCapacity + tDestination) - 1) σz)
        (pad_u width (width - (dataCapacity + tDestination) - 1) σx) C (.m, 0) (.m, 1)
        { state with quantum := carrierT.carrier.targetChannel state.quantum } a b).flatMap
        (tailOutputs positive negative (dataCapacity + positiveDestination)
          (dataCapacity + negativeDestination) repair C)) =
      conjBy (rotOf (if repair then -(Real.pi / 8) else Real.pi / 8)
        (product source (SelectedDataAction.words id axis))) (quantum data state.quantum) := by
  exact complete_compatible data injective axis (CanonicalCompatibleAxes.of_distinct hd)
    dataCapacity tDestination positiveDestination negativeDestination repair outsideT outsideB
    outsideC carrierT positive negative ha hb hc state

theorem correct_compatible (data : WireObservationChart.Certificate ports H)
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
      (injectTRot a b c r) state).map (total data) =
      .ok (conjBy (rotOf (if r.neg then -(Real.pi / 8) else Real.pi / 8)
        (product source (SelectedDataAction.words id axis))) (quantum data state.quantum)) := by
  rw [CanonicalTComposition.correct_compatible dataCapacity width ctx a b c r
    (SelectedDataAction.words ports axis) resolved (SelectedQuarterInstrument.bounds axis)
    (SelectedQuarterInstrument.compatible injective axis hd)
    (SelectedQuarterInstrument.fresh axis _ outsideB)
    (fun hn ↦ SelectedQuarterInstrument.fresh axis _ (outsideC hn))
    carrierT positive negative ha hb hc gadgets fuel state]
  exact congrArg Except.ok (complete_compatible data injective axis hd dataCapacity (ctx.index a)
    (ctx.index b) (ctx.index c) r.neg outsideT outsideB outsideC carrierT positive negative
    ha hb hc state)

theorem correct (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : (axis.map Prod.snd).Nodup) (dataCapacity : Nat) (ctx : Context)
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
      (injectTRot a b c r) state).map (total data) =
      .ok (conjBy (rotOf (if r.neg then -(Real.pi / 8) else Real.pi / 8)
        (product source (SelectedDataAction.words id axis))) (quantum data state.quantum)) := by
  exact correct_compatible data injective axis (CanonicalCompatibleAxes.of_distinct hd)
    dataCapacity ctx a b c r resolved outsideT outsideB outsideC carrierT positive negative ha hb
    hc gadgets fuel state

#verify_clean total_flatMap
#verify_clean conj_sum
#verify_clean post_quarter_compatible
#verify_clean post_quarter
#verify_clean conditional_compatible
#verify_clean conditional
#verify_clean tail_compatible
#verify_clean tail
#verify_clean prefix_total_compatible
#verify_clean prefix_total
#verify_clean complete_compatible
#verify_clean complete
#verify_clean correct_compatible
#verify_clean correct

end FormalRV.Compile.SelectedTChannel
