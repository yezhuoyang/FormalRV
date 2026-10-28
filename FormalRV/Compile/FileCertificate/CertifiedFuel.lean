import FormalRV.Compile.FileCertificate.DynamicFileQuantum
import FormalRV.Compile.Source.SourceFuel
import FormalRV.Compile.Target.TargetFuel

/-!
# Fuel independence at the whole-file quantum certificate

This module proves fuel independence at the common whole-file quantum certificate boundary: sufficient
budgets are supplied by the accepted receipt itself, including all retained runtime branches
(`checked_ready`, `source_stable`, `target_stable`, `correct`).
-/

namespace FormalRV.Compile.CertifiedFuel

open FormalRV.QParamPPM AddressedPauliMatrix TranslationValidation

theorem checked_ready (h : CanonicalPreparation.check dataCapacity sourceWidth action = true) :
    SourceFuel.ready action = true := by
  induction action <;> simp_all [CanonicalPreparation.check, SourceFuel.ready]

variable {source : FormalRV.QParamQEC.Syntax.SourceFile}
  {target : FormalRV.QParamQEC.Syntax.File} {environment : Environment}
  {width dataCapacity sourceWidth : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}
  (c : DynamicFileQuantum.Certificate source target environment width dataCapacity sourceWidth
    place inventory loopBudget callFuel syntaxBudget)

include c in
theorem source_stable (fuel : Nat) (h : callFuel ≤ fuel) :
    Instrument.eval (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth) source.gadgets
      fuel (CheckedExecution.sourceContext environment) (source.progBody.getD .nop) =
    Instrument.eval (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth) source.gadgets
      callFuel (CheckedExecution.sourceContext environment) (source.progBody.getD .nop) := by
  rw [c.structural.sourceBody]
  exact SourceFuel.eval_le _ _ _ _ (checked_ready c.sourceChecked) h

theorem target_stable (budget fuel : Nat) (hb : syntaxBudget ≤ budget) (hf : callFuel ≤ fuel)
    (state : TargetExecution.State (Density width)) :
    GuardedTargetExecution.denote (CursorFileExecution.leaf c.structural) target.gadgets budget fuel
      (CheckedExecution.targetContext environment) target.body state =
    GuardedTargetExecution.denote (CursorFileExecution.leaf c.structural) target.gadgets
      syntaxBudget callFuel (CheckedExecution.targetContext environment) target.body state :=
  TargetFuel.denote_le _ _ _ _ hb hf c.structural.expanded state

theorem correct (budget fuel : Nat) (hb : syntaxBudget ≤ budget) (hf : callFuel ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density c.inputWidth) :
    let start : GuardedObservation.State (Density width) :=
      ⟨DynamicFileStructure.initialCursor environment,
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (CursorFileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf c.structural) target.gadgets
      budget fuel (CheckedExecution.targetContext environment) target.body start.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth) source.gadgets
      fuel (CheckedExecution.sourceContext environment) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (CursorFileExecution.observation (dataCapacity := dataCapacity)
        (sourceWidth := sourceWidth) c.structural initial)) := by
  dsimp only
  rw [target_stable c budget fuel hb hf, source_stable c fuel hf]
  exact ⟨(c.correct initial outcomes ρ).1, (c.correct initial outcomes ρ).2.1⟩

#verify_clean checked_ready
#verify_clean source_stable
#verify_clean target_stable
#verify_clean correct

end FormalRV.Compile.CertifiedFuel
