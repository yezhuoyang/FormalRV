import FormalRV.Compile.Execution.RankedExecution
import FormalRV.Compile.Execution.ExecutionEncoding

/-!
# Encoded-execution endpoint

The public encoded-execution endpoint (`check`, `certify`, `Certificate`) combines actual
source/target matching, concrete code rank and signs, and a checked logical-to-physical encoder. Its
input is an arbitrary logical density matrix. Initial physical codespace membership and all local
quantum laws are derived from finite certificates rather than requested from the caller
(`check_sound`, `checked_correct_with_matrix`, `Certificate.correct`).
-/

namespace FormalRV.Compile.EncodedExecution

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open TranslationValidation
open AddressedPauliMatrix (Placement Density)
open ExecutionSimulation (observe Valid)
open EncodingIsometry (encodeDensity)

structure Certificate (source : SourceFile) (target : File) (environment : Environment)
    (physicalWidth logicalWidth : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) where
  ranked : RankedExecution.Certificate source target environment physicalWidth place inventory
    loopBudget callFuel syntaxBudget
  encoding : ExecutionEncoding.Certificate ranked.execution.code physicalWidth logicalWidth place
    inventory (CheckedExecution.addressing environment)
    (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
      ranked.execution.body)

def certify (source : SourceFile) (target : File) (environment : Environment)
    (physicalWidth logicalWidth : Nat) (place : Placement) (inventory : List GroundFactor)
    (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) :
    Except String (Certificate source target environment physicalWidth logicalWidth place inventory
      loopBudget callFuel syntaxBudget) := do
  let ranked ← RankedExecution.certify source target environment physicalWidth place inventory
    rankProducer loopBudget callFuel syntaxBudget
  if h : ExecutionEncoding.check ranked.execution.code place inventory
      (CheckedExecution.addressing environment)
      (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
        ranked.execution.body) encoding = true then
    return ⟨ranked, ⟨encoding, h⟩⟩
  else throw "encoded certificate: invalid orbit, code range, logical placement or observable action"

def check (source : SourceFile) (target : File) (environment : Environment)
    (physicalWidth logicalWidth : Nat) (place : Placement) (inventory : List GroundFactor)
    (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) : Bool :=
  match certify source target environment physicalWidth logicalWidth place inventory rankProducer
      encoding loopBudget callFuel syntaxBudget with
  | .ok _ => true
  | .error _ => false

theorem check_sound (source : SourceFile) (target : File) (environment : Environment)
    (physicalWidth logicalWidth : Nat) (place : Placement) (inventory : List GroundFactor)
    (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget callFuel syntaxBudget : Nat)
    (h : check source target environment physicalWidth logicalWidth place inventory rankProducer
      encoding loopBudget callFuel syntaxBudget = true) :
    Nonempty (Certificate source target environment physicalWidth logicalWidth place inventory
      loopBudget callFuel syntaxBudget) := by
  unfold check at h
  cases hc : certify source target environment physicalWidth logicalWidth place inventory
      rankProducer encoding loopBudget callFuel syntaxBudget with
  | ok c => exact ⟨c⟩
  | error message => simp [hc] at h

/-- Shared transport for any explicit encoder, including encoders with relative phases.
Code membership and intertwiners remain premises here; finite encoder certificates discharge
them at public endpoints. This is the same execution path used by the orbit certificate. -/
theorem checked_correct_with_matrix
    {source : SourceFile} {target : File} {environment : Environment}
    {physicalWidth logicalWidth : Nat} {place : Placement} {inventory : List GroundFactor}
    {loopBudget callFuel syntaxBudget : Nat}
    (execution : CheckedExecution.Certificate source target environment physicalWidth place
    inventory loopBudget callFuel syntaxBudget)
    (logical : OperatorModel (Fin (2 ^ logicalWidth)))
    (E : Matrix (Fin (2 ^ physicalWidth)) (Fin (2 ^ logicalWidth)) ℂ)
    (codespace : ∀ ρ, AddressedExecution.GlobalSpace execution.code physicalWidth place inventory
      (encodeDensity E ρ))
    (compatible : EncodingSimulation.Compatible
      (EncodingSimulation.ProductCompatible logical (AddressedExecution.model physicalWidth place)
        execution.code (CheckedExecution.addressing environment) E)
      (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
        execution.body))
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
    TargetExecution.Step (Density physicalWidth))
    (ρ : Density logicalWidth) (outcomes : TargetExecution.Pair → Bool) :
    ∃ after logicalOutputs physicalOutputs,
      TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model physicalWidth place)
            execution.code delivery)
          target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          target.body { quantum := encodeDensity E ρ, outcomes := outcomes } = .ok physicalOutputs ∧
      Instrument.eval (ExecutionLaws.sourceLeaf logical execution.code
          (CheckedExecution.addressing environment)) source.gadgets callFuel
          (CheckedExecution.sourceContext environment) execution.body
          (observe {} initial { quantum := ρ, outcomes := outcomes }) = .ok logicalOutputs ∧
      physicalOutputs.map (observe after initial) =
        logicalOutputs.map (EncodingSimulation.stateMap E) ∧
      Valid (AddressedExecution.GlobalSpace execution.code physicalWidth place inventory)
        physicalOutputs := by
  obtain ⟨after, physicalOutputs, ht, hs, hv⟩ :=
    execution.correct initial delivery
      { quantum := encodeDensity E ρ, outcomes := outcomes } (codespace ρ)
  have hn := EncodingSimulation.eval_natural logical (AddressedExecution.model physicalWidth place)
    execution.code (CheckedExecution.addressing environment) E source.gadgets callFuel
    (CheckedExecution.sourceContext environment) execution.body compatible
    (observe {} initial { quantum := ρ, outcomes := outcomes })
  have hstate : EncodingSimulation.stateMap E
      (observe {} initial { quantum := ρ, outcomes := outcomes }) =
      observe {} initial { quantum := encodeDensity E ρ, outcomes := outcomes } := rfl
  rw [hstate, hs] at hn
  cases hl : Instrument.eval (ExecutionLaws.sourceLeaf logical execution.code
      (CheckedExecution.addressing environment)) source.gadgets callFuel
      (CheckedExecution.sourceContext environment) execution.body
      (observe {} initial { quantum := ρ, outcomes := outcomes }) with
  | error reason => simp [hl, Except.map] at hn
  | ok logicalOutputs =>
      refine ⟨after, logicalOutputs, physicalOutputs, ht, rfl, ?_, hv⟩
      simpa [hl, Except.map] using hn

/-- Actual target branches equal the encoding of actual logical-source branches, including all
source-visible records. The checked encoder supplies codespace membership for arbitrary input. -/
theorem Certificate.correct
    {source : SourceFile} {target : File} {environment : Environment}
    {physicalWidth logicalWidth : Nat} {place : Placement} {inventory : List GroundFactor}
    {loopBudget callFuel syntaxBudget : Nat}
    (c : Certificate source target environment physicalWidth logicalWidth place inventory
      loopBudget callFuel syntaxBudget)
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
    TargetExecution.Step (Density physicalWidth))
    (ρ : Density logicalWidth) (outcomes : TargetExecution.Pair → Bool) :
    c.encoding.matrix.conjTranspose * c.encoding.matrix = 1 ∧
      Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.ranked.execution.code) +
        c.ranked.execution.code.k = c.ranked.execution.code.n ∧
      CodeRankCertificate.SignedConsistent c.ranked.execution.code ∧
      ∃ after logicalOutputs physicalOutputs,
        TargetExecution.denote
            (TargetExecution.densityLeaf (AddressedExecution.model physicalWidth place)
              c.ranked.execution.code delivery)
            target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
            target.body { quantum := encodeDensity c.encoding.matrix ρ, outcomes := outcomes } =
          .ok physicalOutputs ∧
        Instrument.eval
            (ExecutionLaws.sourceLeaf (ExecutionEncoding.logicalModel c.encoding.witness)
              c.ranked.execution.code (CheckedExecution.addressing environment))
            source.gadgets callFuel (CheckedExecution.sourceContext environment)
              c.ranked.execution.body
            (observe {} initial { quantum := ρ, outcomes := outcomes }) = .ok logicalOutputs ∧
        physicalOutputs.map (observe after initial) =
          logicalOutputs.map (EncodingSimulation.stateMap c.encoding.matrix) ∧
        Valid (AddressedExecution.GlobalSpace c.ranked.execution.code physicalWidth place inventory)
          physicalOutputs := by
  refine ⟨c.encoding.isometry, c.ranked.rank.rank_correct, c.ranked.rank.signed_consistent, ?_⟩
  exact checked_correct_with_matrix c.ranked.execution
    (ExecutionEncoding.logicalModel c.encoding.witness) c.encoding.matrix
    c.encoding.codespace c.encoding.compatible initial delivery ρ outcomes

#verify_clean check_sound
#verify_clean checked_correct_with_matrix
#verify_clean Certificate.correct

end FormalRV.Compile.EncodedExecution
