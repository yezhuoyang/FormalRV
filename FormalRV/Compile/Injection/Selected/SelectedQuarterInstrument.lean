import FormalRV.Compile.Injection.Selected.SelectedDataAction
import FormalRV.Compile.Injection.Canonical.CanonicalTComposition

/-!
# Selected-data channel of the quarter-correction outputs

This module proves that each actual quarter-correction output has the ideal selected-data channel and its
exact record writes (`output`, `output_compatible`), and that summing the four outcomes removes their common
one-quarter coefficient (`sum`, `sum_compatible`). `bounds`, `fresh`, `distinct` and `compatible` transfer the
source-axis conditions to the placed words.
-/

namespace FormalRV.Compile.SelectedQuarterInstrument

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PauliRotation
open FormalRV.QParamSpecPPM.Junk Instrument
open ObservedPreparationExecution CanonicalSourceExecution CanonicalDataDiscard

variable {source width : Nat} {H : Type*} [Fintype H] [DecidableEq H]
variable {ports : Fin source → Fin width}

theorem bounds (axis : List (FormalRV.PPM.Prog.PKind × Fin source)) :
    ∀ w ∈ SelectedDataAction.words ports axis, w.2 < width := by
  intro w hw
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp hw
  exact (ports old.2).isLt

theorem fresh (axis : List (FormalRV.PPM.Prog.PKind × Fin source)) (destination : Nat)
    (outside : ∀ i, (ports i).val ≠ destination) :
    ∀ w ∈ SelectedDataAction.words ports axis, w.2 ≠ destination := by
  intro w hw
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp hw
  exact outside old.2

theorem distinct (injective : Function.Injective ports)
    (axis : List (FormalRV.PPM.Prog.PKind × Fin source)) (hd : (axis.map Prod.snd).Nodup) :
    ((SelectedDataAction.words ports axis).map Prod.snd).Nodup := by
  simpa only [SelectedDataAction.words, List.map_map, Function.comp_def] using!
    hd.map (Fin.val_injective.comp injective)

theorem compatible (injective : Function.Injective ports)
    (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis) :
    CanonicalCompatibleAxes.Compatible (SelectedDataAction.words ports axis) :=
  CanonicalCompatibleAxes.map hd (fun i ↦ (ports i).val) (Fin.val_injective.comp injective)

theorem output_compatible (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : Nat) (state : State (Density (Fin (2 ^ width))))
    (a b : Bool) :
    quantum data (CanonicalQuarterCorrect.output negative
      (product width (SelectedDataAction.words ports axis))
      (pad_u width (width - (dataCapacity + destination) - 1) σx) first second
      { state with quantum := c.carrier.targetChannel state.quantum } a b).quantum =
      (1 / 4 : ℂ) • conjBy
        (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4)
          (product source (SelectedDataAction.words id axis))) (quantum data state.quantum) := by
  have he := quarter_branch_compatible data injective dataCapacity destination outside
    (SelectedDataAction.words ports axis) (bounds axis) (compatible injective axis hd)
    (fresh axis _ outside) c hc negative (.m, first) (.m, second) state.records a b state.quantum
  dsimp only at he
  rw [CanonicalQuarterChannel.branch_channel_compatible dataCapacity width destination
    (SelectedDataAction.words ports axis) (bounds axis) (compatible injective axis hd)
    (fresh axis _ outside) c hc negative (.m, first) (.m, second) state.records a b state.quantum,
    SelectedDataAction.rotation_quantum data injective axis] at he
  exact he

theorem output (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : (axis.map Prod.snd).Nodup) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : Nat) (state : State (Density (Fin (2 ^ width))))
    (a b : Bool) :
    quantum data (CanonicalQuarterCorrect.output negative
      (product width (SelectedDataAction.words ports axis))
      (pad_u width (width - (dataCapacity + destination) - 1) σx) first second
      { state with quantum := c.carrier.targetChannel state.quantum } a b).quantum =
      (1 / 4 : ℂ) • conjBy
        (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4)
          (product source (SelectedDataAction.words id axis))) (quantum data state.quantum) := by
  exact output_compatible data injective axis (CanonicalCompatibleAxes.of_distinct hd)
    dataCapacity destination outside c hc negative first second state a b

theorem sum_compatible (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : CanonicalCompatibleAxes.Compatible axis) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : Nat) (state : State (Density (Fin (2 ^ width)))) :
    ((CanonicalTComposition.quarterOutputs c (dataCapacity + destination) negative
      (product width (SelectedDataAction.words ports axis)) first second state).map
      (fun s ↦ quantum data s.quantum)).sum =
      conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4)
        (product source (SelectedDataAction.words id axis))) (quantum data state.quantum) := by
  simp only [CanonicalTComposition.quarterOutputs, List.map_flatMap, List.map_map,
    Function.comp_def, output_compatible data injective axis hd dataCapacity destination outside c
      hc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.sum_cons, List.sum_nil]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem sum (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (axis : List (FormalRV.PPM.Prog.PKind × Fin source))
    (hd : (axis.map Prod.snd).Nodup) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : Nat) (state : State (Density (Fin (2 ^ width)))) :
    ((CanonicalTComposition.quarterOutputs c (dataCapacity + destination) negative
      (product width (SelectedDataAction.words ports axis)) first second state).map
      (fun s ↦ quantum data s.quantum)).sum =
      conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4)
        (product source (SelectedDataAction.words id axis))) (quantum data state.quantum) := by
  exact sum_compatible data injective axis (CanonicalCompatibleAxes.of_distinct hd) dataCapacity
    destination outside c hc negative first second state

#verify_clean bounds
#verify_clean fresh
#verify_clean distinct
#verify_clean compatible
#verify_clean output_compatible
#verify_clean output
#verify_clean sum_compatible
#verify_clean sum

end FormalRV.Compile.SelectedQuarterInstrument
