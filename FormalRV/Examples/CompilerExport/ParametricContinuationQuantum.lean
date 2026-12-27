import FormalRV.Examples.CompilerExport.ParametricContinuation
import FormalRV.Compile.Lowering.Resources.ReservationTraversal
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! Whole-file common-producer coverage of the actual loop/call/frame export, uniformly
in its trip count and symbolic exponent. The suffix adds no allocation or record writes. -/
namespace FormalRV.CompilerExportTests.ParametricContinuation

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix
open ParametricRotationCertificate (code environment cursor inventory place mapping)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def expanded (count exponent : Nat) : SourceExecution.Action :=
  .seq (ParametricCallComposition.expanded count exponent)
    (.leaf (CheckedExecution.sourceContext (environment count exponent))
      (.frameP [⟨.lit 0, .z, .q⟩]))

theorem source_expanded (count exponent : Nat) :
    SourceExecution.expand source.gadgets 8
      (CheckedExecution.sourceContext (environment count exponent)) (source.progBody.getD .nop) =
        expanded count exponent := rfl

theorem source_checks (count exponent : Nat) :
    DynamicFileScope.sourceBounds 1 (expanded count exponent) = true ∧
      CanonicalPreparation.check 1 1 (expanded count exponent) = true := by
  simp only [expanded, DynamicFileScope.sourceBounds, CanonicalPreparation.check,
    (ParametricCallComposition.source_checks count exponent).1,
    (ParametricCallComposition.source_checks count exponent).2, Bool.true_and]
  simp [DynamicFileScope.dataFactor, CanonicalPreparation.checkLeaf,
    CanonicalSourceExecution.sourceWords, CanonicalSourceExecution.sourceWord,
    CheckedExecution.sourceContext, environment, Instrument.Context.site,
    Instrument.Context.index, nexpr_eval]
  rfl

theorem header (count exponent : Nat) :
    ValidationTraversal.validateHeader source target (environment count exponent) =
      .ok ⟨code, source.progBody.getD .nop, 1, 0⟩ := by cbv

theorem scope (count exponent : Nat) :
    DynamicFileScope.check source target (environment count exponent)
      (expanded count exponent) (tree count exponent) = true := by
  have collected : DynamicFileScope.collect (GuardedTargetExecution.atoms (tree count exponent)) =
      DynamicFileScope.collect (GuardedTargetExecution.atoms
        (ParametricRotationCertificate.tree count exponent)) := by
    rw [atoms, ReservationTraversal.collect_append]
    simp only [DynamicFileScope.collect, ReservationTraversal.append, List.append_nil]
  simp only [DynamicFileScope.check, header]
  change (DynamicFileScope.sourceBounds 1 (expanded count exponent) &&
    DynamicFileScope.checkBands (count * 2)
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (tree count exponent))).physical &&
    DynamicFileScope.checkBands (count * 4)
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (tree count exponent))).records &&
    DynamicFileScope.checkBands (count * 4)
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (tree count exponent))).syndrome &&
    DynamicFileScope.checkBands 0
      (DynamicFileScope.collect
        (GuardedTargetExecution.atoms (tree count exponent))).logical) = true
  rw [(source_checks count exponent).1, collected, ParametricRotationCertificate.collected]
  have hp := ResourcePitch.uniform_check 0 2 count
  have hc := ResourcePitch.uniform_check 0 4 count
  simpa [ResourcePitch.band, Nat.zero_add, Nat.add_zero, DynamicFileScope.checkBands,
    Bool.and_eq_true] using! And.intro hp hc

theorem layout : VirtualLayout.Valid 9 code.n place inventory := by
  constructor
  · intro a ha i hi
    exact hi
  · intro a ha b hb i hi j hj equal
    have aa : a = ("LogicData", 0) := by simpa [inventory, addresses, address] using! ha
    have bb : b = ("LogicData", 0) := by simpa [inventory, addresses, address] using! hb
    exact ⟨aa.trans bb.symm, equal⟩

theorem actions (count exponent : Nat) : (GuardedTargetExecution.atoms (tree count exponent)).all
    (DynamicFileStructure.checkAction code 9 place inventory) = true := by
  rw [atoms, List.all_append, ParametricRotationCertificate.actions]
  have frame := AddressedActionComplete.checked code (by decide +kernel) layout factors
    (by decide) (by decide) (by decide)
  simpa [DynamicFileStructure.checkAction, AddressedExecution.checkExecutionAction] using! frame

theorem generated (count exponent : Nat) :
    (DynamicFileQuantum.certify source target (environment count exponent)
      rfl 9 1 1 place inventory 258 8 258).isOk = true := by
  have rank : CodeRankCertificate.Certificate code :=
    ⟨FormalRV.Examples.CompilerExport.CodeRankControls.surface3Witness,
      FormalRV.Examples.CompilerExport.CodeRankControls.surface3_accepts⟩
  apply ParametricFileCoverage.complete source target (environment count exponent)
    rfl 9 1 1 place inventory 258 8 258
    (code := code) (body := source.progBody.getD .nop)
    (tree := tree count exponent) (mapping := mapping)
  · rw [header]; rfl
  · rfl
  · decide +kernel
  · exact rank.signed_consistent
  · exact rank.rank_correct
  · rfl
  · exact target_derivation count exponent
  · exact source_derivation count exponent
  · exact scope count exponent
  · exact layout.checked
  · exact actions count exponent
  · exact (show source.progQubits = some (.lit 1) from rfl)
  · change 0 + 1 ≤ 1; decide
  · decide
  · change "LogicData" ≠ "LogicalAncilla"; decide
  · exact (source_checks count exponent).2
  · change ∀ i, CursorLogicalLayout.resolve code 1 inventory
      (cursor 0 0).ports i.val = .ok (mapping i)
    decide +kernel
  · decide +kernel

private def acceptedValue {α : Type} (result : Except String α)
    (accepted : result.isOk = true) : α := by
  cases result with
  | ok value => exact value
  | error message => simp [Except.isOk, Except.toBool] at accepted

def certificate (count exponent : Nat) := acceptedValue
  (DynamicFileQuantum.certify source target (environment count exponent) rfl 9 1 1
    place inventory 258 8 258) (generated count exponent)

theorem correct (count exponent budget fuel : Nat) (hb : 258 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate count exponent).inputWidth) :
    let cert := certificate count exponent
    let start : GuardedObservation.State (Density 9) :=
      ⟨DynamicFileStructure.initialCursor (environment count exponent),
        ⟨EncodingIsometry.encodeDensity cert.encoder ρ, outcomes⟩⟩
    let outputs := cert.structural.replay.plan.run (CursorFileExecution.leaf cert.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf cert.structural) target.gadgets
      budget fuel (CheckedExecution.targetContext (environment count exponent))
      target.body start.physical = .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 1 1) source.gadgets fuel
      (CheckedExecution.sourceContext (environment count exponent)) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity cert.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 1)
        (sourceWidth := 1) cert.structural initial)) :=
  CertifiedFuel.correct (certificate count exponent) budget fuel hb hf initial outcomes ρ

#verify_clean source_expanded
#verify_clean source_checks
#verify_clean header
#verify_clean scope
#verify_clean layout
#verify_clean actions
#verify_clean generated
#verify_clean certificate
#verify_clean correct

end FormalRV.CompilerExportTests.ParametricContinuation
