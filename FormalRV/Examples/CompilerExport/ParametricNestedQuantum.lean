import FormalRV.Examples.CompilerExport.ParametricNestedComposition
import FormalRV.Examples.CompilerExport.ParametricCallQuantum

/-! Uniform common-producer quantum certification for the actual exported nested loop. -/
namespace FormalRV.CompilerExportTests.ParametricNestedComposition

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix
open FormalRV.Examples.CompilerExport
open ParametricRotationCertificate (code inventory place mapping bodyTree)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

abbrev rotation := ParametricCallComposition.rotation

def expanded (count columns exponent : Nat) := SourceExecution.expand source.gadgets 8
  (CheckedExecution.sourceContext (environment count columns exponent)) (source.progBody.getD .nop)

theorem source_expanded (count columns exponent : Nat) : expanded count columns exponent =
    SourceExecution.sequence ((List.range count).map (fun i ↦
      SourceExecution.sequence ((List.range columns).map (fun j ↦
        SourceExecution.Action.leaf (context count columns exponent i j) rotation)))) := by
  simp [expanded, source, ParametricRotationNested.source, SourceExecution.expand,
    SourceExecution.expandBody, context, rotation, ParametricCallComposition.rotation,
    CheckedExecution.sourceContext, environment, Instrument.Context.index,
    nexpr_eval]

theorem trips (rows columns : Nat) :
    (List.range rows).flatMap (fun i ↦ (List.range columns).map (fun j ↦ i * columns + j)) =
      List.range (rows * columns) := by
  induction rows with
  | zero => simp
  | succ rows ih =>
      simp [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]

theorem atoms_sequence (ts : List GuardedTargetExecution.Action) :
    GuardedTargetExecution.atoms (GuardedTargetExecution.sequence ts) =
      ts.flatMap GuardedTargetExecution.atoms := by
  induction ts <;> simp_all [GuardedTargetExecution.sequence, GuardedTargetExecution.atoms]

theorem same_atoms (count columns exponent : Nat) :
    GuardedTargetExecution.atoms (tree count columns exponent) =
      GuardedTargetExecution.atoms
        (ParametricRotationCertificate.tree (count * columns) exponent) := by
  simpa [tree, innerTree, ParametricRotationCertificate.tree, GuardedTargetExecution.atoms,
    atoms_sequence, List.flatMap_map, List.flatMap_assoc] using!
    congrArg (fun indices ↦ indices.flatMap (fun i ↦
      GuardedTargetExecution.atoms (bodyTree exponent i))) (trips count columns)

theorem source_checks (count columns exponent : Nat) :
    DynamicFileScope.sourceBounds 1 (expanded count columns exponent) = true ∧
      CanonicalPreparation.check 1 1 (expanded count columns exponent) = true := by
  have leaf (i j : Nat) :
      DynamicFileScope.sourceBounds 1 (.leaf (context count columns exponent i j) rotation) = true ∧
      CanonicalPreparation.check 1 1
        (.leaf (context count columns exponent i j) rotation) = true := by
    exact ⟨rfl, rfl⟩
  have inner (i : Nat) (indices : List Nat) :
      DynamicFileScope.sourceBounds 1 (SourceExecution.sequence (indices.map (fun j ↦
        SourceExecution.Action.leaf (context count columns exponent i j) rotation))) = true ∧
      CanonicalPreparation.check 1 1 (SourceExecution.sequence (indices.map (fun j ↦
        SourceExecution.Action.leaf (context count columns exponent i j) rotation))) = true := by
    induction indices with
    | nil => exact ⟨rfl, rfl⟩
    | cons j rest ih =>
        simpa only [List.map_cons, SourceExecution.sequence, DynamicFileScope.sourceBounds,
          CanonicalPreparation.check, (leaf i j).1, (leaf i j).2, Bool.true_and] using! ih
  have outer (indices : List Nat) :
      DynamicFileScope.sourceBounds 1 (SourceExecution.sequence (indices.map (fun i ↦
        SourceExecution.sequence ((List.range columns).map (fun j ↦
          SourceExecution.Action.leaf (context count columns exponent i j) rotation))))) = true ∧
      CanonicalPreparation.check 1 1 (SourceExecution.sequence (indices.map (fun i ↦
        SourceExecution.sequence ((List.range columns).map (fun j ↦
          SourceExecution.Action.leaf
            (context count columns exponent i j) rotation))))) = true := by
    induction indices with
    | nil => exact ⟨rfl, rfl⟩
    | cons i rest ih =>
        simpa only [List.map_cons, SourceExecution.sequence, DynamicFileScope.sourceBounds,
          CanonicalPreparation.check, (inner i (List.range columns)).1,
          (inner i (List.range columns)).2, Bool.true_and] using! ih
  rw [source_expanded]
  exact outer (List.range count)

theorem header (count columns exponent : Nat) :
    ValidationTraversal.validateHeader source target (environment count columns exponent) =
      .ok ⟨code, source.progBody.getD .nop, 1, 0⟩ := by cbv

theorem scope (count columns exponent : Nat) :
    DynamicFileScope.check source target (environment count columns exponent)
      (expanded count columns exponent) (tree count columns exponent) = true := by
  simp only [DynamicFileScope.check, header]
  change (DynamicFileScope.sourceBounds 1 (expanded count columns exponent) &&
    DynamicFileScope.checkBands (count * (columns * 2))
      (DynamicFileScope.collect
        (GuardedTargetExecution.atoms (tree count columns exponent))).physical &&
    DynamicFileScope.checkBands (count * (columns * 4))
      (DynamicFileScope.collect
        (GuardedTargetExecution.atoms (tree count columns exponent))).records &&
    DynamicFileScope.checkBands (count * (columns * 4))
      (DynamicFileScope.collect
        (GuardedTargetExecution.atoms (tree count columns exponent))).syndrome &&
    DynamicFileScope.checkBands 0
      (DynamicFileScope.collect
        (GuardedTargetExecution.atoms (tree count columns exponent))).logical)
      = true
  rw [(source_checks count columns exponent).1, same_atoms, ParametricRotationCertificate.collected]
  have hp := ResourcePitch.uniform_check 0 2 (count * columns)
  have hc := ResourcePitch.uniform_check 0 4 (count * columns)
  simpa [ResourcePitch.band, Nat.zero_add, Nat.add_zero, Nat.mul_assoc,
    DynamicFileScope.checkBands, Bool.and_eq_true] using! And.intro hp hc

theorem generated (count columns exponent : Nat) :
    (DynamicFileQuantum.certify source target (environment count columns exponent)
      rfl 9 1 1 place inventory 256 8 256).isOk = true := by
  have rank : CodeRankCertificate.Certificate code :=
    ⟨CodeRankControls.surface3Witness, CodeRankControls.surface3_accepts⟩
  apply ParametricFileCoverage.complete source target (environment count columns exponent)
    rfl 9 1 1 place inventory 256 8 256
    (code := code) (body := source.progBody.getD .nop)
    (tree := tree count columns exponent) (mapping := mapping)
  · rw [header]
    rfl
  · rfl
  · decide +kernel
  · exact rank.signed_consistent
  · exact rank.rank_correct
  · rfl
  · exact targetDerivation count columns exponent
  · exact sourceDerivation count columns exponent
  · exact scope count columns exponent
  · decide +kernel
  · rw [same_atoms]; exact ParametricRotationCertificate.actions (count * columns) exponent
  · exact (show source.progQubits = some (.lit 1) from rfl)
  · change 0 + 1 ≤ 1
    decide +kernel
  · decide +kernel
  · change "LogicData" ≠ "LogicalAncilla"
    decide +kernel
  · exact (source_checks count columns exponent).2
  · change ∀ i, CursorLogicalLayout.resolve code 1 inventory
      (cursor 0 0 0).ports i.val = .ok (mapping i)
    decide +kernel
  · decide +kernel

#verify_clean source_expanded
#verify_clean trips
#verify_clean same_atoms
#verify_clean source_checks
#verify_clean header
#verify_clean scope
#verify_clean generated

end FormalRV.CompilerExportTests.ParametricNestedComposition
