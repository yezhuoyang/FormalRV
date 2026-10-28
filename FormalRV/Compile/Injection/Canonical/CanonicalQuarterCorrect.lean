import FormalRV.Compile.Injection.Canonical.CanonicalQuarterChannel

/-!
# Correctness of the canonical quarter-rotation capsule

This module proves that the actual `quarterRot` source capsule equals its signed rotation branch instrument,
including all external records: `correct` for distinct source axes and `correct_compatible` for compatible
ones, with the branch outputs given by `output`. The helper preparation and readout remain explicit here;
tracing out that helper is left to the data-observation theorem.
-/

namespace FormalRV.Compile.CanonicalQuarterCorrect

open FormalRV.QParamPPM FormalRV.Framework Instrument
open FormalRV.Shor.Program.GateLang FormalRV.PauliRotation FormalRV.QParamSpecPPM.Junk
open CanonicalSourceExecution ObservedPreparationExecution

noncomputable def output {width : Nat} (negative : Bool) (C B : Density (Fin (2 ^ width)))
    (m0 m1 : Nat) (prepared : State (Density (Fin (2 ^ width)))) (a b : Bool) :
    State (Density (Fin (2 ^ width))) :=
  ⟨(1 / 2 : ℂ) • conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C)
      (conjBy (projHalf B b) prepared.quantum),
    ((prepared.write .m m0 a).write .m m1 b).records⟩

theorem correct_compatible (dataCapacity width : Nat) (ctx : Context) (helper : GExpr)
    (m0 m1 : Nat) (different : m0 ≠ m1) (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (bounds : ∀ w ∈ words, w.2 < width) (distinct : CanonicalCompatibleAxes.Compatible words)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index helper)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (carrier : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index helper) = some c)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
        (quarterRot helper m0 m1 r) state =
      .ok ([false, true].flatMap fun a ↦ [false, true].map fun b ↦
        output r.neg (product width words)
          (pad_u width (width - (dataCapacity + ctx.index helper) - 1) σx) m0 m1
          { state with quantum := c.carrier.targetChannel state.quantum } a b) := by
  have hd : (CReg.m, m0) ≠ (.m, m1) := fun h ↦ different (congrArg Prod.snd h)
  rw [CanonicalQuarterExecution.eval_pin dataCapacity width ctx helper m0 m1 r words
    resolved c carrier gadgets fuel state, ExternalQuarterExecution.expansion _ _ _ _ _ _ hd]
  apply congrArg Except.ok
  apply List.flatMap_congr
  intro a _
  apply List.map_congr_left
  intro b _
  have hq := CanonicalQuarterChannel.branch_channel_compatible dataCapacity width (ctx.index helper)
    words bounds distinct fresh c carrier r.neg (.m, m0) (.m, m1) state.records a b state.quantum
  have hr := (ExternalQuarterExecution.records r.neg
    (product width words * pad_u width (width - (dataCapacity + ctx.index helper) - 1) σz)
    (pad_u width (width - (dataCapacity + ctx.index helper) - 1) σx)
    (product width words) (.m, m0) (.m, m1) hd
    { state with quantum := c.carrier.targetChannel state.quantum } a b).1
  exact congrArg₂ State.mk hq hr

theorem correct (dataCapacity width : Nat) (ctx : Context) (helper : GExpr)
    (m0 m1 : Nat) (different : m0 ≠ m1) (r : RotSym) (words : List Word)
    (resolved : sourceWords dataCapacity width ctx r.axis = some words)
    (bounds : ∀ w ∈ words, w.2 < width) (distinct : (words.map Prod.snd).Nodup)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + ctx.index helper)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (carrier : CanonicalPreparation.carrier dataCapacity width .yState (ctx.index helper) = some c)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State (Density (Fin (2 ^ width)))) :
    eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
        (quarterRot helper m0 m1 r) state =
      .ok ([false, true].flatMap fun a ↦ [false, true].map fun b ↦
        output r.neg (product width words)
          (pad_u width (width - (dataCapacity + ctx.index helper) - 1) σx) m0 m1
          { state with quantum := c.carrier.targetChannel state.quantum } a b) := by
  exact correct_compatible dataCapacity width ctx helper m0 m1 different r words resolved bounds
    (CanonicalCompatibleAxes.of_distinct distinct) fresh c carrier gadgets fuel state

#verify_clean correct_compatible
#verify_clean correct

end FormalRV.Compile.CanonicalQuarterCorrect
