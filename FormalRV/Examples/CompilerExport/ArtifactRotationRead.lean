import FormalRV.Compile.ArtifactRead
import FormalRV.Compile.ArtifactText
import FormalRV.Compile.ArtifactReflection
import FormalRV.Examples.CompilerExport.GeneratedControlComparison

/-! Read the native rotation/preparation/guard example directly, then reuse its existing
symbolic body comparison. The resulting target decoding holds for every context, not a
finite list of rotation exponents. Physical/quantum coverage remains a separate obligation. -/
namespace FormalRV.CompilerExportTests.ArtifactRotationRead

open FormalRV.Compile
open GeneratedPrimitiveComparison (cfg)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/RotationContext.qppm"
artifact_text_def targetBytes from "FormalRV/Examples/CompilerExport/RotationContextFixture.qec"
artifact_qec_def parsedTarget := ArtifactRead.target targetBytes

theorem source_read : ArtifactRead.source sourceBytes = some RotationContextFixture.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some parsedTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  decide +kernel

def candidate := ComparedProgramSyntax.generate GeneratedControlComparison.Rotation.compiled.2
  100 parsedTarget.body.spine

theorem compared : candidate.isSome = true := by decide +kernel

def certificate := candidate.get compared

noncomputable def comparison (ctx : TargetExecution.Context) :=
  certificate.comparison.construct cfg.code RotationContextFixture.target.mergedDecls
    parsedTarget.gadgets 0 ctx

theorem parsed_decodes (ctx : TargetExecution.Context) :
    (TargetDerivationProducer.certify parsedTarget.gadgets certificate.comparison.budget 0 ctx
      parsedTarget.body.spine).isSome = true :=
  TargetDerivationComplete.accepted (comparison ctx).secondDecoding

theorem raw_decodes (ctx : TargetExecution.Context) :
    ((ArtifactRead.target targetBytes).map fun file ↦
      (TargetDerivationProducer.certify file.gadgets certificate.comparison.budget 0 ctx
        file.body.spine).isSome) = some true := by
  rw [target_read]
  exact congrArg some (parsed_decodes ctx)

theorem exponent_subtraction_keeps_positive_sign :
    ArtifactRead.readSourceRotation
      "ppmrot(pi/2^(e-1)) Z q[0] with 1 magic states anc[0,2) c[0,3)".toList =
      some (.ppmRot false [{ qubit := .lit 0, kind := .z, reg := .q }]
        (.sub (.var "e") (.lit 1)) (.lit 1) (.lit 0) (.lit 2) (.lit 0) (.lit 3)) := by rfl

theorem undeclared_commutation_rejected :
    (ArtifactRead.readTargetLeaf 0 []
      ("ppmrot(pi/2^e) Z[LogicData[0][0]] with 1 magic states rounds=1 " ++
        "ancilla[0,2) c[0,3)").toList).isNone = true := by decide +kernel

def environment (exponent : Nat) : TranslationValidation.Environment :=
  { vars := [("e", exponent)] }

private theorem initial (exponent : Nat) :
    ScopedSparseReplay.Invariant cfg GeneratedPrimitiveComparison.offset 0 (environment exponent)
      (CheckedExecution.sourceContext (environment exponent)) CallEntryState.empty
      ({} : GuardedPreparationCursor.Cursor) := by
  refine ⟨Nat.zero_le _, ⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordFamilies.Tracks.empty _ _, rfl, rfl, rfl⟩⟩
  · funext name
    exact SourceScope.scalar_lookup _ _
  · intro i
    rfl

private theorem floors (exponent : Nat) :
    ScopedResourceContext.Invariant cfg (environment exponent) GeneratedPrimitiveComparison.offset
      CallEntryState.empty ({} : GuardedPreparationCursor.Cursor) := by
  refine ⟨by simp, by simp [environment], by simp [environment], by simp [environment], ?_⟩
  exact GeneratedProgramFraming.names

private theorem fresh (exponent : Nat) : ChoiceSpine.Fresh (environment exponent) := by
  intro serial
  have yes : ChoiceSpine.yesName serial ≠ "e" := by
    intro equal
    have size := congrArg String.length equal
    simp only [ChoiceSpine.yesName, String.length_append] at size
    change 4 + serial.repr.length = 1 at size
    omega
  have no : ChoiceSpine.noName serial ≠ "e" := by
    intro equal
    have size := congrArg String.length equal
    simp only [ChoiceSpine.noName, String.length_append] at size
    change 4 + serial.repr.length = 1 at size
    omega
  simp [environment, List.lookup, beq_eq_false_iff_ne.mpr yes, beq_eq_false_iff_ne.mpr no]

noncomputable def replayTarget (exponent : Nat) :=
  certificate.construct GeneratedProgramFraming.names (environment exponent) parsedTarget.gadgets 0

/-- All exponents and both measurement branches reuse the actual emitted target body. -/
theorem certified_from_empty (exponent fuel : Nat) :
    (SparseReplay.certifyAll cfg.code parsedTarget.mergedDecls [{}]
      (SourceExecution.expand RotationContextFixture.source.gadgets fuel
        (CheckedExecution.sourceContext (environment exponent))
        (RotationContextFixture.source.progBody.getD .nop))
      (replayTarget exponent).tree).isSome = true := by
  have ready : PlacedAllocation.Ready (environment exponent)
      GeneratedPrimitiveComparison.offset.logical 0 CallEntryState.empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [CallEntryState.empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨_, replay, _⟩ := GeneratedControlComparison.Rotation.compiled.2.correct
    (environment exponent) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ initial exponent)
    (fun c member ↦ List.mem_singleton.mp member ▸ floors exponent)
    ready (by decide) (by decide) (by decide) (by decide)
    (by simp [SymbolicSelectorRange.Holds]) (fresh exponent) fuel
  exact (certificate.replay GeneratedProgramFraming.names (environment exponent)
    parsedTarget.gadgets 0 replay).accepted (by simp)

theorem raw_source_replayed (exponent fuel : Nat) :
    ((ArtifactRead.source sourceBytes).map fun source ↦
      (SparseReplay.certifyAll cfg.code parsedTarget.mergedDecls [{}]
        (SourceExecution.expand source.gadgets fuel
          (CheckedExecution.sourceContext (environment exponent)) (source.progBody.getD .nop))
        (replayTarget exponent).tree).isSome) = some true := by
  rw [source_read]
  exact congrArg some (certified_from_empty exponent fuel)

/-- The replay tree is the expansion of the independently read native QEC body. -/
theorem raw_target_replayed (exponent budget fuel : Nat)
    (enough : certificate.comparison.budget ≤ budget) :
    ((ArtifactRead.target targetBytes).map fun target ↦
      GuardedTargetExecution.expand target.gadgets budget fuel
        (CallAtomicCorrespondence.context (environment exponent)
          GeneratedPrimitiveComparison.offset) target.body.spine) =
      some (.ok (replayTarget exponent).tree) := by
  rw [target_read]
  exact congrArg some (TargetFuel.expand_le parsedTarget.gadgets _ _ enough (Nat.zero_le fuel)
    (replayTarget exponent).decoding.expands)

#verify_clean source_read
#verify_clean target_read
#verify_clean compared
#verify_clean parsed_decodes
#verify_clean raw_decodes
#verify_clean exponent_subtraction_keeps_positive_sign
#verify_clean undeclared_commutation_rejected
#verify_clean certified_from_empty
#verify_clean raw_source_replayed
#verify_clean raw_target_replayed

end FormalRV.CompilerExportTests.ArtifactRotationRead
