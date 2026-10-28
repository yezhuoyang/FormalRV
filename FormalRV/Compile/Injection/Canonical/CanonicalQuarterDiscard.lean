import FormalRV.Compile.Injection.Canonical.CanonicalHelperDiscard
import FormalRV.Compile.Injection.Canonical.CanonicalQuarterCorrect

/-!
# Quarter capsule with its helper discarded

This module proves that discarding the actual quarter-capsule helper gives four equally weighted branches of
the signed rotation on all remaining wires, with no restriction on the old helper correlations.
`reset_commutes` and `readout_commutes` move the rotation past the helper reset and readout, `branch` and
`branch_compatible` give the per-branch equations, and `correct` and `correct_compatible` state the observed
capsule (`observe`, `output`); `sum_output` sums the four branches.
-/

namespace FormalRV.Compile.CanonicalQuarterDiscard

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PauliRotation
open FormalRV.QParamSpecPPM.Junk Instrument QuarterRotEncapsulation
open PreparationExecution ObservedPreparationExecution CanonicalSourceExecution
open CanonicalHelperDiscard
open FormalRV.Shor.Program.GateLang
open scoped BigOperators

theorem reset_commutes (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (U : Density (Fin (2 ^ width)))
    (commutes : GenericQuarterChannel.CommutesAt U (width - (dataCapacity + destination) - 1))
    (ρ : Density (Fin (2 ^ width))) :
    conjBy U (c.carrier.targetChannel ρ) = c.carrier.targetChannel (conjBy U ρ) := by
  rw [Carrier.target_eq_kraus, Carrier.target_eq_kraus]
  simp only [conjBy, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro old _
  change conjBy U (conjBy (c.carrier.kraus old) ρ) =
    conjBy (c.carrier.kraus old) (conjBy U ρ)
  apply conjBy_comm_of
  rw [CanonicalInjectionReset.y_kraus dataCapacity width destination c hc old]
  exact commutes _

theorem readout_commutes {width wire : Nat} (U : Density (Fin (2 ^ width)))
    (commutes : GenericQuarterChannel.CommutesAt U wire) (outcome : Bool)
    (ρ : Density (Fin (2 ^ width))) :
    conjBy U (conjBy (projHalf (pad_u width wire σx) outcome) ρ) =
      conjBy (projHalf (pad_u width wire σx) outcome) (conjBy U ρ) := by
  apply conjBy_comm_of
  cases outcome <;>
    simp [projHalf, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      commutes σx]

theorem branch_compatible (dataCapacity width destination : Nat)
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
    forget c (ExternalQuarterExecution.branch negative (C * Z) B C first second
      ⟨c.carrier.targetChannel ρ, initial⟩ a b).quantum =
      (1 / 4 : ℂ) • forget c
        (conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C) ρ) := by
  dsimp only
  have available := (CanonicalPreparation.carrier_available dataCapacity width .yState
    destination).mp (by rw [hc]; rfl)
  have bound : dataCapacity + destination < width := by
    change dataCapacity + destination + 1 ≤ width at available
    omega
  have commutes := (CanonicalInjectionRelations.commutes width words bounds
    ⟨dataCapacity + destination, bound⟩ fresh).rotOf
    (if negative then -(Real.pi / 4) else Real.pi / 4)
  rw [CanonicalQuarterChannel.branch_channel_compatible dataCapacity width destination words bounds
    distinct fresh c hc negative first second initial a b ρ, forget_smul,
    readout_commutes _ commutes, reset_commutes dataCapacity width destination c hc _ commutes,
    readout dataCapacity width destination c hc, smul_smul]
  norm_num

theorem branch (dataCapacity width destination : Nat)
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
    forget c (ExternalQuarterExecution.branch negative (C * Z) B C first second
      ⟨c.carrier.targetChannel ρ, initial⟩ a b).quantum =
      (1 / 4 : ℂ) • forget c
        (conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C) ρ) := by
  exact branch_compatible dataCapacity width destination words bounds
    (CanonicalCompatibleAxes.of_distinct distinct) fresh c hc negative first second initial a b ρ

noncomputable def observe {width : Nat} (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (state : State (Density (Fin (2 ^ width)))) : State (Density (Fin c.spectators)) :=
  ⟨forget c state.quantum, state.records⟩

noncomputable def output {width : Nat} (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (negative : Bool) (C : Density (Fin (2 ^ width))) (m0 m1 : Nat)
    (state : State (Density (Fin (2 ^ width)))) (a b : Bool) :
    State (Density (Fin c.spectators)) :=
  ⟨(1 / 4 : ℂ) • forget c
      (conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C) state.quantum),
    ((state.write .m m0 a).write .m m1 b).records⟩

theorem correct_compatible (dataCapacity width : Nat) (ctx : Context) (helper : GExpr)
    (m0 m1 : Nat) (different : m0 ≠ m1) (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (bounds : ∀ w ∈ words, w.2 < width) (distinct : CanonicalCompatibleAxes.Compatible words)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index helper)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index helper) = some c)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    (eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
      (quarterRot helper m0 m1 r) state).map (List.map (observe c)) =
      .ok ([false, true].flatMap fun a ↦ [false, true].map fun b ↦
        output c r.neg (product width words) m0 m1 state a b) := by
  rw [CanonicalQuarterCorrect.correct_compatible dataCapacity width ctx helper m0 m1 different r
    words
    resolved bounds distinct fresh c hc gadgets fuel state]
  simp only [Except.map, List.map_flatMap, List.map_map, Function.comp_def]
  apply congrArg Except.ok
  apply List.flatMap_congr
  intro a _
  apply List.map_congr_left
  intro b _
  have hq := branch_compatible dataCapacity width (ctx.index helper) words bounds distinct fresh c
    hc
    r.neg (.m, m0) (.m, m1) state.records a b state.quantum
  dsimp only at hq
  rw [CanonicalQuarterChannel.branch_channel_compatible dataCapacity width (ctx.index helper) words
    bounds distinct fresh c hc r.neg (.m, m0) (.m, m1) state.records a b state.quantum] at hq
  exact congrArg₂ State.mk hq rfl

theorem correct (dataCapacity width : Nat) (ctx : Context) (helper : GExpr)
    (m0 m1 : Nat) (different : m0 ≠ m1) (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (bounds : ∀ w ∈ words, w.2 < width) (distinct : (words.map Prod.snd).Nodup)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index helper)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index helper) = some c)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    (eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
      (quarterRot helper m0 m1 r) state).map (List.map (observe c)) =
      .ok ([false, true].flatMap fun a ↦ [false, true].map fun b ↦
        output c r.neg (product width words) m0 m1 state a b) := by
  exact correct_compatible dataCapacity width ctx helper m0 m1 different r words resolved bounds
    (CanonicalCompatibleAxes.of_distinct distinct) fresh c hc gadgets fuel state

theorem sum_output {width : Nat} (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (negative : Bool) (C : Density (Fin (2 ^ width))) (m0 m1 : Nat)
    (state : State (Density (Fin (2 ^ width)))) :
    (([false, true].flatMap fun a ↦ [false, true].map fun b ↦
      output c negative C m0 m1 state a b).map State.quantum).sum =
      forget c (conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C)
        state.quantum) := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, output]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

#verify_clean reset_commutes
#verify_clean readout_commutes
#verify_clean branch_compatible
#verify_clean branch
#verify_clean correct_compatible
#verify_clean correct
#verify_clean sum_output

end FormalRV.Compile.CanonicalQuarterDiscard
