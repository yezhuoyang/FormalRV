import FormalRV.Examples.CompilerExport.ParametricRotationExpansion

/-! Whole-file reservation scope for every trip count of the exported rotation loop. -/
namespace FormalRV.CompilerExportTests.ParametricRotationCertificate

open FormalRV.Compile FormalRV.QParamPPM

theorem collected (count exponent : Nat) :
    DynamicFileScope.collect (GuardedTargetExecution.atoms (tree count exponent)) =
      { physical := (List.range count).map (fun i ↦ (i * 2, i * 2 + 2))
        records := (List.range count).map (fun i ↦ (i * 4, i * 4 + 4)) } := by
  have aux (indices : List Nat) :
      DynamicFileScope.collect (GuardedTargetExecution.atoms
        (GuardedTargetExecution.sequence (indices.map (bodyTree exponent)))) =
        { physical := indices.map (fun i ↦ (i * 2, i * 2 + 2))
          records := indices.map (fun i ↦ (i * 4, i * 4 + 4)) } := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
        simp [GuardedTargetExecution.sequence, GuardedTargetExecution.atoms,
          bodyTree, DynamicFileScope.collect, request, ih]
  simpa [tree, GuardedTargetExecution.atoms] using! aux (List.range count)

theorem source_bounds (count exponent : Nat) :
    DynamicFileScope.sourceBounds 1 (expanded count exponent) = true := by
  have aux (indices : List Nat) : DynamicFileScope.sourceBounds 1
      (SourceExecution.sequence (indices.map (fun i ↦ SourceExecution.Action.leaf
        (context count exponent i) (.ppmRot false [⟨.lit 0, .z, .q⟩]
          (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))))) = true := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
        simpa [SourceExecution.sequence, DynamicFileScope.sourceBounds,
          DynamicFileScope.dataFactor, context, CheckedExecution.sourceContext,
          Instrument.Context.site, Instrument.Context.index, environment,
          nexpr_eval] using! ih
  simpa [expanded, source, ParametricRotationLoop.source, SourceExecution.expand,
    SourceExecution.expandBody, CheckedExecution.sourceContext, environment, context,
    Instrument.Context.index, nexpr_eval,
    Nat.zero_add, Nat.sub_zero] using! aux (List.range count)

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
  rw [source_bounds, collected]
  have hp := ResourcePitch.uniform_check 0 2 count
  have hc := ResourcePitch.uniform_check 0 4 count
  simpa [ResourcePitch.band, Nat.zero_add, Nat.add_zero,
    DynamicFileScope.checkBands, Bool.and_eq_true] using! And.intro hp hc

#verify_clean collected
#verify_clean source_bounds
#verify_clean header
#verify_clean scope

end FormalRV.CompilerExportTests.ParametricRotationCertificate
