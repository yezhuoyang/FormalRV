import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactMetadata
import FormalRV.Compile.Preparation.CheckedPreparationExecution
import FormalRV.Compile.Preparation.PhysicalPreparation
import FormalRV.Compile.Preparation.CanonicalPreparationExecution

/-!
Dynamic-preparation certificates whose source and target ASTs are obtained directly from raw
artifact text. The executable checker admits only the supported surface grammar and checked
rank/resource/action derivation. Finite semantic layout and initialization evidence then yields
the logical quantum theorem for these same parsed files.
-/

namespace FormalRV.Compile.DecodedPreparation

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)
open PreparationExecution (Ports DeliveryModel delivery)
open ObservedPreparationExecution (LogicalModel Kraus observeState)
open EncodingIsometry (encodeDensity)

structure Certificate (sourceText targetText : String) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) where
  source : SourceFile
  target : File
  sourceRead : ArtifactRead.source sourceText = some source
  targetRead : ArtifactRead.target targetText = some target
  sourceSurface : ArtifactSurface.sourceLines source = some (ArtifactSurface.significantLines sourceText)
  targetSurface : ArtifactSurface.significantLines targetText = ArtifactSurface.targetLines target
  sourceNames : ArtifactMetadata.sourceFile source = true
  targetMetadata : ArtifactMetadata.file target = true
  execution : CheckedPreparationExecution.Certificate source target environment width place inventory
    loopBudget callFuel syntaxBudget

def certify (sourceText targetText : String) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (rankProducer : RankedExecution.WitnessProducer)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) :
    Except String (Certificate sourceText targetText environment width place inventory
      loopBudget callFuel syntaxBudget) :=
  match hs : ArtifactRead.source sourceText with
  | none => .error "decoded preparation: unsupported or invalid QPPM surface"
  | some source =>
    match ht : ArtifactRead.target targetText with
    | none => .error "decoded preparation: unsupported or invalid QEC surface"
    | some target => do
      if hss : ArtifactSurface.checkSource sourceText source = true then
        if hts : ArtifactSurface.checkTarget targetText target = true then
          if hn : ArtifactMetadata.sourceFile source = true then
            if hm : ArtifactMetadata.file target = true then
              let execution ← CheckedPreparationExecution.certify source target environment width place
                inventory rankProducer loopBudget callFuel syntaxBudget
              return ⟨source, target, hs, ht, ArtifactSurface.checkSource_sound _ _ hss,
                ArtifactSurface.checkTarget_sound _ _ hts, hn, hm, execution⟩
            else throw "decoded preparation: invalid reconstructed target metadata"
          else throw "decoded preparation: invalid source identifier or unsupported expression"
        else throw "decoded preparation: independent QEC surface check failed"
      else throw "decoded preparation: independent QPPM surface check failed"

def check (sourceText targetText : String) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (rankProducer : RankedExecution.WitnessProducer)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) : Bool :=
  match certify sourceText targetText environment width place inventory rankProducer
      loopBudget callFuel syntaxBudget with
  | .ok _ => true
  | .error _ => false

theorem check_sound (sourceText targetText : String) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (rankProducer : RankedExecution.WitnessProducer) (loopBudget callFuel syntaxBudget : Nat)
    (h : check sourceText targetText environment width place inventory rankProducer
      loopBudget callFuel syntaxBudget = true) :
    Nonempty (Certificate sourceText targetText environment width place inventory
      loopBudget callFuel syntaxBudget) := by
  unfold check at h
  cases hc : certify sourceText targetText environment width place inventory rankProducer
      loopBudget callFuel syntaxBudget with
  | ok c => exact ⟨c⟩
  | error message => simp [hc] at h

variable {sourceText targetText : String} {environment : Environment}
    {width : Nat} {place : Placement} {inventory : List GroundFactor}
    {loopBudget callFuel syntaxBudget : Nat}

theorem Certificate.ast_unique
    (c d : Certificate sourceText targetText environment width place inventory loopBudget callFuel syntaxBudget) :
    c.source = d.source ∧ c.target = d.target :=
  ⟨Option.some.inj (c.sourceRead.symm.trans d.sourceRead),
    Option.some.inj (c.targetRead.symm.trans d.targetRead)⟩

theorem Certificate.correct {logicalWidth : Nat}
    (c : Certificate sourceText targetText environment width place inventory loopBudget callFuel syntaxBudget)
    (logical : LogicalModel (Fin (2 ^ logicalWidth))) (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (compatible : PreparationObservedSimulation.Compatible logical (AddressedExecution.model width place)
      c.execution.code c.target.mergedDecls services observations c.execution.matched)
    (servicesValid : ∀ action ∈ c.execution.instructions,
      PreparationMatch.DeliveryLaws c.execution.code width place inventory services action)
    (encoding : PreparationInitial.EncodingCertificate c.execution.code width logicalWidth place inventory)
    (initialObservation : PreparationInitial.Certificate
      (observations (CheckedPreparationExecution.initialCursor environment).ports) encoding.matrix)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool) (ρ : Density logicalWidth) :
    ArtifactRead.source sourceText = some c.source ∧
      ArtifactRead.target targetText = some c.target ∧
      encoding.matrix.conjTranspose * encoding.matrix = 1 ∧
      Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.execution.code) +
        c.execution.code.k = c.execution.code.n ∧
      CodeRankCertificate.SignedConsistent c.execution.code ∧
      ∃ outputs,
        TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model width place) c.execution.code (delivery services))
          c.target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          c.target.body { quantum := encodeDensity encoding.matrix ρ, outcomes := outcomes } = .ok outputs ∧
        Instrument.eval (ObservedPreparationExecution.sourceLeaf logical) c.source.gadgets callFuel
          (CheckedExecution.sourceContext environment) c.execution.body { quantum := ρ, records := initial } =
            .ok (outputs.map (observeState (observations c.execution.after.ports) c.execution.after.records initial)) ∧
        ExecutionSimulation.Valid (AddressedExecution.GlobalSpace c.execution.code width place inventory) outputs :=
  ⟨c.sourceRead, c.targetRead, c.execution.encoded_correct logical services observations compatible
    servicesValid encoding initialObservation initial outcomes ρ⟩

/-- Raw-file correctness with normalized delivery and physical branch probabilities. The
Gram certificate prevents observation from concealing an incorrectly scaled target state. -/
theorem Certificate.physical_correct {logicalWidth : Nat}
    (c : Certificate sourceText targetText environment width place inventory loopBudget callFuel syntaxBudget)
    (logical : LogicalModel (Fin (2 ^ logicalWidth))) (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : PhysicalPreparation.Evidence c.execution logical services observations)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool) (ρ : Density logicalWidth) :
    ArtifactRead.source sourceText = some c.source ∧
      ArtifactRead.target targetText = some c.target ∧
      e.encoding.matrix.conjTranspose * e.encoding.matrix = 1 ∧
      Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.execution.code) +
        c.execution.code.k = c.execution.code.n ∧
      CodeRankCertificate.SignedConsistent c.execution.code ∧
      ∃ outputs,
        TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model width place) c.execution.code (delivery services))
          c.target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          c.target.body { quantum := encodeDensity e.encoding.matrix ρ, outcomes := outcomes } = .ok outputs ∧
        Instrument.eval (ObservedPreparationExecution.sourceLeaf logical) c.source.gadgets callFuel
          (CheckedExecution.sourceContext environment) c.execution.body { quantum := ρ, records := initial } =
            .ok (outputs.map (observeState (observations c.execution.after.ports) c.execution.after.records initial)) ∧
        ExecutionSimulation.Valid (AddressedExecution.GlobalSpace c.execution.code width place inventory) outputs ∧
        (∀ state ∈ outputs, Matrix.trace ((observations c.execution.after.ports).run state.quantum) =
          Matrix.trace state.quantum) ∧
        (∀ event : (CReg → Nat → Bool) → Bool,
          ExecutionObservation.eventWeight event
            (outputs.map (observeState (observations c.execution.after.ports) c.execution.after.records initial)) =
          ExecutionObservation.eventWeight event
            (outputs.map (ExecutionSimulation.observe c.execution.after.records initial))) :=
  ⟨c.sourceRead, c.targetRead, e.correct c.execution logical services observations initial outcomes ρ⟩

/-- Both parsed files, canonical source registers, normalized physical preparation, and
every source-record event are connected by one proof-carrying endpoint. -/
theorem Certificate.canonical_correct {logicalWidth dataCapacity : Nat}
    (c : Certificate sourceText targetText environment width place inventory loopBudget callFuel syntaxBudget)
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : CanonicalPreparationExecution.Evidence c.execution dataCapacity logicalWidth services observations)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool) (ρ : Density logicalWidth) :
    ArtifactRead.source sourceText = some c.source ∧
      ArtifactRead.target targetText = some c.target ∧
      e.physical.encoding.matrix.conjTranspose * e.physical.encoding.matrix = 1 ∧
      Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.execution.code) +
        c.execution.code.k = c.execution.code.n ∧
      CodeRankCertificate.SignedConsistent c.execution.code ∧
      ∃ outputs,
        TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model width place) c.execution.code (delivery services))
          c.target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          c.target.body
          { quantum := encodeDensity e.physical.encoding.matrix ρ
            outcomes := outcomes } = .ok outputs ∧
        Instrument.eval (CanonicalPreparation.sourceLeaf dataCapacity logicalWidth)
          c.source.gadgets callFuel (CheckedExecution.sourceContext environment) c.execution.body
          { quantum := ρ, records := initial } =
            .ok (outputs.map (observeState (observations c.execution.after.ports) c.execution.after.records initial)) ∧
        ExecutionSimulation.Valid (AddressedExecution.GlobalSpace c.execution.code width place inventory) outputs ∧
        (∀ state ∈ outputs, Matrix.trace ((observations c.execution.after.ports).run state.quantum) =
          Matrix.trace state.quantum) ∧
        (∀ event : (CReg → Nat → Bool) → Bool,
          ExecutionObservation.eventWeight event
            (outputs.map (observeState (observations c.execution.after.ports) c.execution.after.records initial)) =
          ExecutionObservation.eventWeight event
            (outputs.map (ExecutionSimulation.observe c.execution.after.records initial))) :=
  ⟨c.sourceRead, c.targetRead, e.correct c.execution services observations initial outcomes ρ⟩

#verify_clean check_sound
#verify_clean Certificate.ast_unique
#verify_clean Certificate.correct
#verify_clean Certificate.physical_correct
#verify_clean Certificate.canonical_correct

end FormalRV.Compile.DecodedPreparation
