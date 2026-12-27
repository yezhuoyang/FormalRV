import FormalRV.Examples.CompilerExport.ParametricCallComposition

/-! Uniform quantum producer acceptance of the actual OCaml-exported gadget-call loop. -/
namespace FormalRV.CompilerExportTests.ParametricCallComposition

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix
open FormalRV.Examples.CompilerExport
open ParametricRotationCertificate (code environment cursor inventory place mapping bodyTree)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def rotation : QParamPPMAST := .ppmRot false [⟨.lit 0, .z, .q⟩] (.var "e") (.lit 5)
  (.lit 0) (.lit 2) (.lit 0) (.lit 4)

def expanded (count exponent : Nat) := SourceExecution.expand source.gadgets 8
  (CheckedExecution.sourceContext (environment count exponent)) (source.progBody.getD .nop)

theorem source_expanded (count exponent : Nat) : expanded count exponent =
    SourceExecution.sequence ((List.range count).map (fun i ↦
      SourceExecution.Action.leaf (context count exponent i) rotation)) := by
  simp [expanded, source, ParametricRotationCall.source, SourceExecution.expand,
    SourceExecution.expandBody, context, ParametricRotationCertificate.context, rotation,
    CheckedExecution.sourceContext, environment, Instrument.Context.index,
    nexpr_eval]

theorem same_atoms (count exponent : Nat) : GuardedTargetExecution.atoms (tree count exponent) =
    GuardedTargetExecution.atoms (ParametricRotationCertificate.tree count exponent) := by
  have aux (indices : List Nat) :
      GuardedTargetExecution.atoms
        (GuardedTargetExecution.sequence (indices.map (callTree exponent))) =
      GuardedTargetExecution.atoms
        (GuardedTargetExecution.sequence (indices.map (bodyTree exponent))) := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
        simp [GuardedTargetExecution.sequence, GuardedTargetExecution.atoms, callTree, ih]
  simpa [tree, ParametricRotationCertificate.tree, GuardedTargetExecution.atoms]
    using! aux (List.range count)

theorem source_checks (count exponent : Nat) :
    DynamicFileScope.sourceBounds 1 (expanded count exponent) = true ∧
      CanonicalPreparation.check 1 1 (expanded count exponent) = true := by
  have leaf (i : Nat) :
      DynamicFileScope.sourceBounds 1 (.leaf (context count exponent i) rotation) = true ∧
        CanonicalPreparation.check 1 1 (.leaf (context count exponent i) rotation) = true := by
    simp [DynamicFileScope.sourceBounds, DynamicFileScope.dataFactor, CanonicalPreparation.check,
      CanonicalPreparation.checkLeaf, CanonicalSourceExecution.sourceWords,
      CanonicalSourceExecution.sourceWord, rotation, context, ParametricRotationCertificate.context,
      Instrument.Context.site, Instrument.Context.called, Instrument.mapAt,
      Instrument.Context.index,
      source, ParametricRotationCall.source, CheckedExecution.sourceContext, environment,
      nexpr_eval, FormalRV.Shor.Program.GateLang.idxVar]
    rfl
  have aux (indices : List Nat) :
      DynamicFileScope.sourceBounds 1 (SourceExecution.sequence (indices.map (fun i ↦
        SourceExecution.Action.leaf (context count exponent i) rotation))) = true ∧
      CanonicalPreparation.check 1 1 (SourceExecution.sequence (indices.map (fun i ↦
        SourceExecution.Action.leaf (context count exponent i) rotation))) = true := by
    induction indices with
    | nil => exact ⟨rfl, rfl⟩
    | cons i rest ih =>
        simpa only [List.map_cons, SourceExecution.sequence, DynamicFileScope.sourceBounds,
          CanonicalPreparation.check, (leaf i).1, (leaf i).2, Bool.true_and] using! ih
  rw [source_expanded]
  exact aux (List.range count)

theorem header (count exponent : Nat) :
    ValidationTraversal.validateHeader source target (environment count exponent) =
      .ok ⟨code, source.progBody.getD .nop, 1, 0⟩ := by cbv

theorem scope (count exponent : Nat) :
    DynamicFileScope.check source target (environment count exponent)
      (expanded count exponent) (tree count exponent) = true := by
  simp only [DynamicFileScope.check, header]
  change (DynamicFileScope.sourceBounds 1 (expanded count exponent) &&
    DynamicFileScope.checkBands (count * 2)
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (tree count exponent))).physical &&
    DynamicFileScope.checkBands (count * 4)
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (tree count exponent))).records &&
    DynamicFileScope.checkBands (count * 4)
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (tree count exponent))).syndrome &&
    DynamicFileScope.checkBands 0
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (tree count exponent))).logical)
      = true
  rw [(source_checks count exponent).1, same_atoms, ParametricRotationCertificate.collected]
  have hp := ResourcePitch.uniform_check 0 2 count
  have hc := ResourcePitch.uniform_check 0 4 count
  simpa [ResourcePitch.band, Nat.zero_add, Nat.add_zero,
    DynamicFileScope.checkBands, Bool.and_eq_true] using! And.intro hp hc

theorem generated (count exponent : Nat) :
    (DynamicFileQuantum.certify source target (environment count exponent)
      rfl 9 1 1 place inventory 256 8 256).isOk = true := by
  have rank : CodeRankCertificate.Certificate code :=
    ⟨CodeRankControls.surface3Witness, CodeRankControls.surface3_accepts⟩
  apply ParametricFileCoverage.complete source target (environment count exponent)
    rfl 9 1 1 place inventory 256 8 256
    (code := code) (body := source.progBody.getD .nop)
    (tree := tree count exponent) (mapping := mapping)
  · rw [header]
    rfl
  · rfl
  · decide +kernel
  · exact rank.signed_consistent
  · exact rank.rank_correct
  · rfl
  · exact targetDerivation count exponent
  · exact sourceDerivation count exponent
  · exact scope count exponent
  · decide +kernel
  · rw [same_atoms]; exact ParametricRotationCertificate.actions count exponent
  · exact (show source.progQubits = some (.lit 1) from rfl)
  · change 0 + 1 ≤ 1
    decide +kernel
  · decide +kernel
  · change "LogicData" ≠ "LogicalAncilla"
    decide +kernel
  · exact (source_checks count exponent).2
  · change ∀ i, CursorLogicalLayout.resolve code 1 inventory
      (cursor 0 0).ports i.val = .ok (mapping i)
    decide +kernel
  · decide +kernel

#verify_clean source_expanded
#verify_clean same_atoms
#verify_clean source_checks
#verify_clean header
#verify_clean scope
#verify_clean generated

end FormalRV.CompilerExportTests.ParametricCallComposition
