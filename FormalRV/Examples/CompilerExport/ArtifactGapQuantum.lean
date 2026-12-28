import FormalRV.Compile.FileCertificate.ArtifactFileQuantum
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Examples.CompilerExport.ParameterGapUniform

/-! Raw-file quantum correctness for an actual OCaml parameter branch with unused slots.
The all-natural-parameter proof checks the parsed, printer-normalized syntax through the
existing sparse replay and quantum checker. Both files are read independently in Lean. -/
namespace FormalRV.CompilerExportTests.ArtifactGapQuantum

open FormalRV.Compile
open AddressedPauliMatrix TranslationValidation
open ParameterGapFixture (source)
open ParameterGap (place inventory)
open ParameterGapUniform (env)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/ParameterGap.qppm"
artifact_text_def targetBytes from "FormalRV/Examples/CompilerExport/ParameterGapFixture.qec"
artifact_qec_def target := ArtifactRead.target targetBytes

theorem source_read : ArtifactRead.source sourceBytes = some source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some target := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  decide +kernel

def candidate (n : Nat) := ArtifactFileQuantum.certify sourceBytes targetBytes (env n) rfl
  3 0 2 place inventory 32 8 32

private def quantumCandidate (n : Nat) := FileQuantum.certify source target (env n) rfl
  3 0 2 place inventory 32 8 32

private def protocol := ((readPrefix (target.body.spine.drop 4)).get (by decide)).1

private def tree (n : Nat) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence
    ((List.range (1 - (1 - (1 - n)))).map (fun _ ↦ ParameterGapUniform.t0)))
    (.seq (GuardedTargetExecution.sequence
      ((List.range (1 - (1 - n))).map (fun _ ↦ ParameterGapUniform.t1)))
      (.seq (.atom (.preparation .tState "LogicalAncilla" (2, 3)))
        (.seq (.atom (.measurement (env n)
          ((ParameterGapUniform.ctx n).frame.protocol "LogicalAncilla" protocol))) .skip)))

private def decoding (n : Nat) : TargetComposition.Derivation target.gadgets 32 8
    (ParameterGapUniform.ctx n) target.body.spine (tree n) := by
  apply TargetComposition.Derivation.range (fun _ ↦ ParameterGapUniform.t0)
  · intro i hi
    exact .preparation rfl .nil
  · apply TargetComposition.Derivation.range (fun _ ↦ ParameterGapUniform.t1)
    · intro i hi
      exact .preparation rfl .nil
    · exact .preparation rfl (.protocol protocol .nil)

private theorem replay (n : Nat) :
    (SparseReplay.certifyAll ParameterGap.code target.mergedDecls
      [DynamicFileStructure.initialCursor (env n)] (ParameterGapUniform.expanded n)
      (tree n)).isSome = true := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    have bound : 1 - (n + 1) = 0 := by omega
    change ParameterGapUniform.replayCheck (env (n + 1))
      (ParameterGapUniform.expanded (n + 1)) (tree (n + 1)) = true
    rw [ParameterGapUniform.source_succ]
    simp only [tree, bound]
    rfl

private theorem header (n : Nat) : ValidationTraversal.validateHeader source target (env n) =
    .ok ⟨ParameterGap.code, source.progBody.getD .nop, 0, 3⟩ := by cbv

private theorem scope (n : Nat) : DynamicFileScope.check source target (env n)
    (ParameterGapUniform.expanded n) (tree n) = true := by
  simp only [DynamicFileScope.check, header]
  cases n with
  | zero => decide +kernel
  | succ n =>
    have bound : 1 - (n + 1) = 0 := by omega
    rw [ParameterGapUniform.source_succ]
    simp only [tree, bound]
    rfl

private theorem actions (n : Nat) : (GuardedTargetExecution.atoms (tree n)).all
    (DynamicFileStructure.checkAction ParameterGap.code 3 place inventory) = true := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    have bound : 1 - (n + 1) = 0 := by omega
    simp only [tree, bound]
    rfl

private theorem structural (n : Nat) :
    (FileStructure.certify source target (env n) 3 place inventory 32 8 32).isOk = true :=
  FileStructure.certify_complete source target (env n) 3 place inventory 32 8 32
    (by rw [header]; rfl) rfl (by decide +kernel)
    ParameterGap.block.rank.signed_consistent ParameterGap.block.rank.rank_correct rfl
    (decoding n).expands (replay n) (scope n) ParameterGap.layout (actions n)

private theorem quantum_accepted (n : Nat) : (quantumCandidate n).isOk = true := by
  apply FileQuantum.sparse_complete
  have accepted := structural n
  cases hs : FileStructure.certify source target (env n) 3 place inventory 32 8 32 with
  | error message => simp [hs, Except.isOk, Except.toBool] at accepted
  | ok receipt =>
    have code_eq : receipt.code = ParameterGap.code := by
      have declared := receipt.codeDeclared
      change [ParameterGap.code] = [receipt.code] at declared
      simpa only [List.cons.injEq, and_true] using! declared.symm
    apply FileQuantum.certifySparse_complete source target (env n) rfl 3 0 2
      place inventory 32 8 32 receipt hs rfl (by change 0 ≤ 0; omega) (by omega)
      (by change "LogicData" ≠ "LogicalAncilla"; decide)
    · simpa only [ParameterGapUniform.expanded, receipt.sourceBody, Option.getD_some]
        using! ParameterGapUniform.source_bounds n
    · rw [code_eq]
      change (CursorLogicalLayout.generate ParameterGap.code 0 2 inventory
        (DynamicFileStructure.initialCursor {}).ports).isOk = true
      decide +kernel

theorem accepted (n : Nat) : (candidate n).isOk = true := by
  unfold candidate
  refine (ArtifactFileQuantum.certify_isOk source_read target_read).trans ?_
  exact quantum_accepted n

-- Avoid reducing the character reader again when extracting the quantum maps.
def certificate (n : Nat) : ArtifactFileQuantum.Certificate sourceBytes targetBytes (env n)
    3 0 2 place inventory 32 8 32 :=
  ⟨source, target, source_read, target_read,
    (quantumCandidate n).toOption.get (by
      have h := quantum_accepted n
      cases he : quantumCandidate n with
      | error message => simp [he, Except.isOk, Except.toBool] at h
      | ok receipt => rfl)⟩

theorem actual_files_correct (n budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (certificate n).quantum.inputWidth) :
    let c := (certificate n).quantum
    let start : GuardedObservation.State (Density 3) :=
      ⟨DynamicFileStructure.initialCursor (env n),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (FileExecution.leaf c.structural) start
    ((ArtifactRead.target targetBytes).map fun file ↦
      GuardedTargetExecution.denote (FileExecution.leaf c.structural) file.gadgets
        budget fuel (CheckedExecution.targetContext (env n)) file.body start.physical) =
      some (.ok (outputs.map GuardedObservation.State.physical)) ∧
    ((ArtifactRead.source sourceBytes).map fun file ↦
      FormalRV.QParamPPM.Instrument.eval (CanonicalPreparation.sourceLeaf 0 2) file.gadgets
        fuel (CheckedExecution.sourceContext (env n)) (file.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩) =
      some (.ok (outputs.map (FileExecution.observation (dataCapacity := 0)
        (sourceWidth := 2) c.structural initial))) :=
  (certificate n).correct budget fuel hb hf initial outcomes ρ

#verify_clean source_read
#verify_clean target_read
#verify_clean accepted
#verify_clean actual_files_correct

namespace Controls

artifact_text_def wrongDeliveryBytes from
  "compiler/test/fixtures/translation/ParameterGapWrongDelivery.qec"
artifact_text_def reusedBandBytes from
  "compiler/test/fixtures/translation/ParameterGapReusedBand.qec"
artifact_qec_def wrongDelivery := ArtifactRead.target wrongDeliveryBytes
artifact_qec_def reusedBand := ArtifactRead.target reusedBandBytes

theorem delivery_read : ArtifactRead.target wrongDeliveryBytes = some wrongDelivery := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars wrongDeliveryBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem alias_read : ArtifactRead.target reusedBandBytes = some reusedBand := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars reusedBandBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem wrong_delivery_refused (n : Fin 2) :
    (ArtifactFileQuantum.certify sourceBytes wrongDeliveryBytes (env n) rfl
      3 0 2 place inventory 32 8 32).isOk = false := by
  refine (ArtifactFileQuantum.certify_isOk source_read delivery_read).trans ?_
  revert n
  decide +kernel

theorem reused_band_refused (n : Fin 2) :
    (ArtifactFileQuantum.certify sourceBytes reusedBandBytes (env n) rfl
      3 0 2 place inventory 32 8 32).isOk = false := by
  refine (ArtifactFileQuantum.certify_isOk source_read alias_read).trans ?_
  revert n
  decide +kernel

#verify_clean delivery_read
#verify_clean alias_read
#verify_clean wrong_delivery_refused
#verify_clean reused_band_refused

end Controls

end FormalRV.CompilerExportTests.ArtifactGapQuantum
