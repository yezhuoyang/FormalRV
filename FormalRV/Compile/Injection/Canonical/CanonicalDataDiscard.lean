import FormalRV.Compile.Injection.DisjointHelperObservation
import FormalRV.Compile.Injection.Canonical.CanonicalTResetChannel

/-!
# Selected-data observation of the canonical quarter and T-prefix branches

This module gives the quarter-rotation and corrected T-prefix branches one shared selected-data
observation: `quantum` and `observe` discard every unselected wire, whether its service executed or
its storage was only reserved. `quarter_branch` and `t_prefix` state the observed branch equations,
`quarter_branch_compatible` and `t_prefix_compatible` take compatible rather than distinct Pauli
axes, and `quarter_correct` gives the observed output `quarterOutput` of the complete quarter
capsule.
-/

namespace FormalRV.Compile.CanonicalDataDiscard

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PauliRotation
open FormalRV.QParamSpecPPM.Junk Instrument QuarterRotEncapsulation
open PreparationExecution ObservedPreparationExecution CanonicalSourceExecution
open FormalRV.Shor.Program.GateLang

variable {source width : Nat} {H : Type*} [Fintype H]
variable {ports : Fin source → Fin width}

noncomputable def quantum (data : WireObservationChart.Certificate ports H)
    (ρ : Density (Fin (2 ^ width))) : Density (Fin (2 ^ source)) :=
  BlockObservation.reduce (ρ.submatrix data.index data.index)

theorem quantum_smul (data : WireObservationChart.Certificate ports H)
    (r : ℂ) (ρ : Density (Fin (2 ^ width))) :
    quantum data (r • ρ) = r • quantum data ρ := by
  ext i j
  simp [quantum, BlockObservation.reduce, Finset.mul_sum]

noncomputable def observe (data : WireObservationChart.Certificate ports H)
    (state : State (Density (Fin (2 ^ width)))) : State (Density (Fin (2 ^ source))) :=
  ⟨quantum data state.quantum, state.records⟩

theorem quarter_branch_compatible (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (distinct : CanonicalCompatibleAxes.Compatible words)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : ExternalInjectionBranches.Slot)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : Density (Fin (2 ^ width))) :
    let C := product width words
    let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
    let B := pad_u width (width - (dataCapacity + destination) - 1) σx
    quantum data (ExternalQuarterExecution.branch negative (C * Z) B C first second
      ⟨c.carrier.targetChannel ρ, initial⟩ a b).quantum =
      (1 / 4 : ℂ) • quantum data
        (conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C) ρ) := by
  exact DisjointHelperObservation.canonical_transport ports injective data dataCapacity
    destination c hc outside _ _ _ (CanonicalQuarterDiscard.branch_compatible dataCapacity width
      destination words bounds distinct fresh c hc negative first second initial a b ρ)

theorem quarter_branch (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (distinct : (words.map Prod.snd).Nodup)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : ExternalInjectionBranches.Slot)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : Density (Fin (2 ^ width))) :
    let C := product width words
    let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
    let B := pad_u width (width - (dataCapacity + destination) - 1) σx
    quantum data (ExternalQuarterExecution.branch negative (C * Z) B C first second
      ⟨c.carrier.targetChannel ρ, initial⟩ a b).quantum =
      (1 / 4 : ℂ) • quantum data
        (conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C) ρ) := by
  exact quarter_branch_compatible data injective dataCapacity destination outside words bounds
    (CanonicalCompatibleAxes.of_distinct distinct) fresh c hc negative first second initial a b ρ

theorem t_prefix_compatible (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (distinct : CanonicalCompatibleAxes.Compatible words)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (first second : ExternalInjectionBranches.Slot) (different : first ≠ second)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : Density (Fin (2 ^ width))) :
    let C := product width words
    let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
    let B := pad_u width (width - (dataCapacity + destination) - 1) σx
    quantum data (ExternalInjectionBranches.guard first (rotOf (Real.pi / 4) C)
      (ExternalInjectionBranches.branch (C * Z) B C first second
        ⟨c.carrier.targetChannel ρ, initial⟩ a b)).quantum =
      (1 / 4 : ℂ) • quantum data (conjBy (rotOf (Real.pi / 8) C) ρ) := by
  exact DisjointHelperObservation.canonical_transport ports injective data dataCapacity
    destination (CanonicalTResetChannel.yReference c)
    (CanonicalTResetChannel.reference_found dataCapacity width destination c hc) outside _ _ _
    (CanonicalTResetChannel.branch_discard_compatible dataCapacity width destination words bounds
      distinct
      fresh c hc first second different initial a b ρ)

theorem t_prefix (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (dataCapacity destination : Nat)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + destination)
    (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (distinct : (words.map Prod.snd).Nodup)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (first second : ExternalInjectionBranches.Slot) (different : first ≠ second)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : Density (Fin (2 ^ width))) :
    let C := product width words
    let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
    let B := pad_u width (width - (dataCapacity + destination) - 1) σx
    quantum data (ExternalInjectionBranches.guard first (rotOf (Real.pi / 4) C)
      (ExternalInjectionBranches.branch (C * Z) B C first second
        ⟨c.carrier.targetChannel ρ, initial⟩ a b)).quantum =
      (1 / 4 : ℂ) • quantum data (conjBy (rotOf (Real.pi / 8) C) ρ) := by
  exact t_prefix_compatible data injective dataCapacity destination outside words bounds
    (CanonicalCompatibleAxes.of_distinct distinct) fresh c hc first second different initial a b ρ

noncomputable def quarterOutput (data : WireObservationChart.Certificate ports H)
    (negative : Bool) (C : Density (Fin (2 ^ width))) (m0 m1 : Nat)
    (state : State (Density (Fin (2 ^ width)))) (a b : Bool) :
    State (Density (Fin (2 ^ source))) :=
  ⟨(1 / 4 : ℂ) • quantum data
      (conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C) state.quantum),
    ((state.write .m m0 a).write .m m1 b).records⟩

theorem quarter_correct_compatible (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (dataCapacity : Nat) (ctx : Context) (helper : GExpr)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + ctx.index helper)
    (m0 m1 : Nat) (different : m0 ≠ m1) (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (bounds : ∀ w ∈ words, w.2 < width) (distinct : CanonicalCompatibleAxes.Compatible words)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index helper)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index helper) = some c)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    (eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
      (quarterRot helper m0 m1 r) state).map (List.map (observe data)) =
      .ok ([false, true].flatMap fun a ↦ [false, true].map fun b ↦
        quarterOutput data r.neg (product width words) m0 m1 state a b) := by
  rw [CanonicalQuarterCorrect.correct_compatible dataCapacity width ctx helper m0 m1 different r
    words
    resolved bounds distinct fresh c hc gadgets fuel state]
  simp only [Except.map, List.map_flatMap, List.map_map, Function.comp_def]
  apply congrArg Except.ok
  apply List.flatMap_congr
  intro a _
  apply List.map_congr_left
  intro b _
  have hq := quarter_branch_compatible data injective dataCapacity (ctx.index helper) outside words
    bounds
    distinct fresh c hc r.neg (.m, m0) (.m, m1) state.records a b state.quantum
  dsimp only at hq
  rw [CanonicalQuarterChannel.branch_channel_compatible dataCapacity width (ctx.index helper) words
    bounds distinct fresh c hc r.neg (.m, m0) (.m, m1) state.records a b state.quantum] at hq
  exact congrArg₂ State.mk hq rfl

theorem quarter_correct (data : WireObservationChart.Certificate ports H)
    (injective : Function.Injective ports) (dataCapacity : Nat) (ctx : Context) (helper : GExpr)
    (outside : ∀ i, (ports i).val ≠ dataCapacity + ctx.index helper)
    (m0 m1 : Nat) (different : m0 ≠ m1) (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (bounds : ∀ w ∈ words, w.2 < width) (distinct : (words.map Prod.snd).Nodup)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index helper)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index helper) = some c)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    (eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
      (quarterRot helper m0 m1 r) state).map (List.map (observe data)) =
      .ok ([false, true].flatMap fun a ↦ [false, true].map fun b ↦
        quarterOutput data r.neg (product width words) m0 m1 state a b) := by
  exact quarter_correct_compatible data injective dataCapacity ctx helper outside m0 m1 different
    r words resolved bounds (CanonicalCompatibleAxes.of_distinct distinct) fresh c hc gadgets fuel
    state

#verify_clean quantum_smul
#verify_clean quarter_branch_compatible
#verify_clean quarter_branch
#verify_clean t_prefix_compatible
#verify_clean t_prefix
#verify_clean quarter_correct_compatible
#verify_clean quarter_correct

end FormalRV.Compile.CanonicalDataDiscard
