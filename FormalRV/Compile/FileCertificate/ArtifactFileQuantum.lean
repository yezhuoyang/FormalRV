import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.FileCertificate.FileFuel

/-!
# Whole-file quantum certification from file text

This module certifies whole files quantumly, sparse-capable, from independently read file text
(`certify`, `Certificate`, `certify_isOk`, `Certificate.correct`). The common checker accepts reserved
allocation gaps as emitted by parameter branches. Reader equations keep certificates tied to the supplied
bytes. Existing dense APIs remain unchanged.
-/

namespace FormalRV.Compile.ArtifactFileQuantum

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open AddressedPauliMatrix TranslationValidation

structure Certificate (sourceText targetText : String) (environment : Environment)
    (width dataCapacity sourceWidth : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) where
  source : SourceFile
  target : File
  sourceRead : ArtifactRead.source sourceText = some source
  targetRead : ArtifactRead.target targetText = some target
  quantum : FileQuantum.Certificate source target environment width dataCapacity sourceWidth
    place inventory loopBudget callFuel syntaxBudget

def certify (sourceText targetText : String) (environment : Environment)
    (empty : environment.ancilla = fun _ ↦ none) (width dataCapacity sourceWidth : Nat)
    (place : Placement) (inventory : List GroundFactor) (loopBudget callFuel syntaxBudget : Nat) :
    Except String (Certificate sourceText targetText environment width dataCapacity sourceWidth
      place inventory loopBudget callFuel syntaxBudget) :=
  match hs : ArtifactRead.source sourceText, ht : ArtifactRead.target targetText with
  | some source, some target => do
      let quantum ← FileQuantum.certify source target environment empty width dataCapacity
        sourceWidth place inventory loopBudget callFuel syntaxBudget
      return ⟨source, target, hs, ht, quantum⟩
  | none, _ => .error "source file: unsupported or malformed QPPM syntax"
  | _, none => .error "target file: unsupported or malformed QEC syntax"

theorem certify_isOk (hs : ArtifactRead.source sourceText = some source)
    (ht : ArtifactRead.target targetText = some target) :
    (certify sourceText targetText environment empty width dataCapacity sourceWidth place inventory
      loopBudget callFuel syntaxBudget).isOk =
    (FileQuantum.certify source target environment empty width dataCapacity sourceWidth
      place inventory loopBudget callFuel syntaxBudget).isOk := by
  unfold certify
  split
  · rename_i source' target' hs' ht'
    have source_eq : source' = source := Option.some.inj (hs'.symm.trans hs)
    have target_eq : target' = target := Option.some.inj (ht'.symm.trans ht)
    subst source'
    subst target'
    cases FileQuantum.certify source target environment empty width dataCapacity sourceWidth
      place inventory loopBudget callFuel syntaxBudget <;> rfl
  all_goals simp_all

variable {sourceText targetText : String} {environment : Environment}
  {width dataCapacity sourceWidth : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}
  (c : Certificate sourceText targetText environment width dataCapacity sourceWidth place inventory
    loopBudget callFuel syntaxBudget)

/-- Accepted raw files have the existing source/target quantum correspondence at every
sufficient execution budget. The statement reparses the supplied text on both sides. -/
theorem Certificate.correct (budget fuel : Nat) (hb : syntaxBudget ≤ budget)
    (hf : callFuel ≤ fuel) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density c.quantum.inputWidth) :
    let start : GuardedObservation.State (Density width) :=
      ⟨DynamicFileStructure.initialCursor environment,
        ⟨EncodingIsometry.encodeDensity c.quantum.encoder ρ, outcomes⟩⟩
    let outputs := c.quantum.structural.replay.plan.run
      (FileExecution.leaf c.quantum.structural) start
    ((ArtifactRead.target targetText).map fun target ↦
      GuardedTargetExecution.denote (FileExecution.leaf c.quantum.structural) target.gadgets
        budget fuel (CheckedExecution.targetContext environment) target.body start.physical) =
      some (.ok (outputs.map GuardedObservation.State.physical)) ∧
    ((ArtifactRead.source sourceText).map fun source ↦
      Instrument.eval (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth) source.gadgets
        fuel (CheckedExecution.sourceContext environment) (source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.quantum.sourceEncoder ρ, initial⟩) =
      some (.ok (outputs.map (FileExecution.observation (dataCapacity := dataCapacity)
        (sourceWidth := sourceWidth) c.quantum.structural initial))) := by
  dsimp only
  rw [c.targetRead, c.sourceRead]
  have result := FileFuel.correct c.quantum budget fuel hb hf initial outcomes ρ
  exact ⟨congrArg some result.1, congrArg some result.2⟩

#verify_clean certify
#verify_clean certify_isOk
#verify_clean Certificate.correct

end FormalRV.Compile.ArtifactFileQuantum
