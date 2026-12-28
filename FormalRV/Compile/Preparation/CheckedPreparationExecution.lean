import FormalRV.Compile.Preparation.PreparationObservedSimulation
import FormalRV.Compile.Preparation.PreparationInitial
import FormalRV.Compile.Execution.ExecutionEncoding
import FormalRV.Compile.Execution.RankedExecution

/-!
# File-level quantum certificates with dynamic preparation

This module gives file-level quantum certificates with dynamic preparation. The executable stage
(`certify`, `check`, `check_sound`) produces a `Certificate` after checking the original source and
target trees, all resource bands, code rank and signs, and the changing port and record derivation
from the `initialCursor`. The semantic stage uses finite operator diagrams for delivery and
observation (`Certificate.observed_correct`). An initial encoder and finite observation equations
yield `Certificate.encoded_correct` for arbitrary logical input, without an assumed initial physical
codespace or an assumed source/target channel equality.
-/

namespace FormalRV.Compile.CheckedPreparationExecution

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File CodeBlock)
open TranslationValidation
open AddressedPauliMatrix (Placement Density)
open PreparationExecution (Ports DeliveryModel delivery)
open PreparationMatch (Cursor)
open ObservedPreparationExecution (LogicalModel Kraus observeState)
open EncodingIsometry (encodeDensity)

def initialCursor (environment : Environment) : Cursor :=
  { ports := { addressing := CheckedExecution.addressing environment } }

structure Certificate (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) where
  code : CodeBlock
  codeDeclared : target.codes = [code]
  rank : CodeRankCertificate.Certificate code
  body : QParamPPMAST
  sourceBody : source.progBody = some body
  shape : ValidationTraversal.checkFile source target environment loopBudget callFuel = true
  instructions : List TargetExecution.Action
  expanded : TargetExecution.expand target.gadgets syntaxBudget callFuel
    (CheckedExecution.targetContext environment) target.body.spine = .ok instructions
  after : Cursor
  matched : PreparationMatch.Derivation code target.mergedDecls (initialCursor environment)
    (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
    body) instructions after
  operators : instructions.all (PreparationMatch.quantumCheck code width place inventory) = true

def certify (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (producer : RankedExecution.WitnessProducer)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) :
    Except String (Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget) := do
  if hshape : ValidationTraversal.checkFile source target environment loopBudget callFuel =
    true then
    match hc : target.codes with
    | [code] =>
      let some witness := producer code | throw "preparation certificate: missing code-rank witness"
      let some rank := CodeRankCertificate.certify code witness
        | throw "preparation certificate: invalid rank or dependency signs"
      match hs : source.progBody with
      | none => throw "preparation certificate: absent source body"
      | some body =>
        match he : TargetExecution.expand target.gadgets syntaxBudget callFuel
            (CheckedExecution.targetContext environment) target.body.spine with
        | .error message => throw message
        | .ok instructions =>
          let some matched := PreparationMatch.certifyAll code target.mergedDecls
              (initialCursor environment)
              (SourceExecution.expand source.gadgets callFuel
                (CheckedExecution.sourceContext environment) body) instructions
            | throw "preparation certificate: source/target action, port or record mismatch"
          if ho : instructions.all (PreparationMatch.quantumCheck code width place inventory) =
            true then
            return ⟨code, hc, rank, body, hs, hshape, instructions, he, matched.val,
              matched.property, ho⟩
          else throw "preparation certificate: invalid observable supports or virtual placement"
    | _ => throw "preparation certificate: expected one declared code"
  else throw "preparation certificate: whole-file scope, protocol or resource check failed"

def check (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (producer : RankedExecution.WitnessProducer)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) : Bool :=
  match certify source target environment width place inventory producer loopBudget callFuel
    syntaxBudget with
  | .ok _ => true
  | .error _ => false

theorem check_sound (source : SourceFile) (target : File) (environment : Environment)
    (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (producer : RankedExecution.WitnessProducer) (loopBudget callFuel syntaxBudget : Nat)
    (h : check source target environment width place inventory producer loopBudget callFuel
    syntaxBudget = true) :
    Nonempty (Certificate source target environment width place inventory loopBudget callFuel
    syntaxBudget) := by
  unfold check at h
  cases hc : certify source target environment width place inventory producer loopBudget callFuel
    syntaxBudget with
  | ok c => exact ⟨c⟩
  | error message => simp [hc] at h

variable {source : SourceFile} {target : File} {environment : Environment}
  {width : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}

theorem Certificate.observed_correct {L : Type*} [Fintype L] [DecidableEq L]
    (c : Certificate source target environment width place inventory loopBudget callFuel
    syntaxBudget) (logical : LogicalModel L) (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) L)
    (compatible : PreparationObservedSimulation.Compatible logical
    (AddressedExecution.model width place)
      c.code target.mergedDecls services observations c.matched)
    (servicesValid : ∀ action ∈ c.instructions,
      PreparationMatch.DeliveryLaws c.code width place inventory services action)
    (initial : CReg → Nat → Bool) (state : TargetExecution.State (Density width))
    (hs : AddressedExecution.GlobalSpace c.code width place inventory state.quantum) :
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.code) + c.code.k = c.code.n ∧
      CodeRankCertificate.SignedConsistent c.code ∧
      ∃ outputs,
        TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model width place) c.code
          (delivery services))
          target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          target.body state = .ok outputs ∧
        Instrument.eval (ObservedPreparationExecution.sourceLeaf logical) source.gadgets callFuel
          (CheckedExecution.sourceContext environment) c.body
          (observeState (observations (initialCursor environment).ports) {} initial state) =
            .ok (outputs.map (observeState (observations c.after.ports) c.after.records initial)) ∧
        ExecutionSimulation.Valid (AddressedExecution.GlobalSpace c.code width place inventory)
        outputs := by
  refine ⟨c.rank.rank_correct, c.rank.signed_consistent, ?_⟩
  exact PreparationObservedSimulation.execution_correct logical c.code target.mergedDecls
    width place inventory services observations initial source.gadgets target.gadgets
    (CheckedExecution.sourceContext environment) (CheckedExecution.targetContext environment)
    c.body target.body callFuel callFuel syntaxBudget c.instructions c.expanded
    (initialCursor environment) c.after c.matched compatible c.operators servicesValid state hs

/-- For arbitrary logical input, all initialization, range and initial-observation conditions
follow from finite certificates. The remaining layout evidence is operator equality, not a
postulated channel equation; concrete producers must discharge it for the actual allocation. -/
theorem Certificate.encoded_correct {logicalWidth : Nat}
    (c : Certificate source target environment width place inventory loopBudget callFuel
    syntaxBudget)
    (logical : LogicalModel (Fin (2 ^ logicalWidth))) (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (compatible : PreparationObservedSimulation.Compatible logical
    (AddressedExecution.model width place)
      c.code target.mergedDecls services observations c.matched)
    (servicesValid : ∀ action ∈ c.instructions,
      PreparationMatch.DeliveryLaws c.code width place inventory services action)
    (encoding : PreparationInitial.EncodingCertificate c.code width logicalWidth place inventory)
    (initialObservation : PreparationInitial.Certificate
      (observations (initialCursor environment).ports) encoding.matrix)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density logicalWidth) : encoding.matrix.conjTranspose * encoding.matrix = 1 ∧
      Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.code) + c.code.k = c.code.n ∧
      CodeRankCertificate.SignedConsistent c.code ∧
      ∃ outputs,
        TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model width place) c.code
          (delivery services))
          target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          target.body { quantum := encodeDensity encoding.matrix ρ, outcomes := outcomes } =
          .ok outputs ∧
        Instrument.eval (ObservedPreparationExecution.sourceLeaf logical) source.gadgets callFuel
          (CheckedExecution.sourceContext environment) c.body { quantum := ρ, records := initial } =
            .ok (outputs.map (observeState (observations c.after.ports) c.after.records initial)) ∧
        ExecutionSimulation.Valid (AddressedExecution.GlobalSpace c.code width place inventory)
          outputs := by
  have hobs : observeState (observations (initialCursor environment).ports) {} initial
      { quantum := encodeDensity encoding.matrix ρ, outcomes := outcomes } =
        { quantum := ρ, records := initial } := by
    change ({ quantum := ((observations (initialCursor environment).ports).run
      (encodeDensity encoding.matrix ρ)), records := initial } : Instrument.State
      (Density logicalWidth)) = _
    rw [initialObservation.correct]
  have result := c.observed_correct logical services observations compatible servicesValid initial
    { quantum := encodeDensity encoding.matrix ρ, outcomes := outcomes } (encoding.codespace ρ)
  rw [hobs] at result
  exact ⟨encoding.isometry, result⟩

#verify_clean check_sound
#verify_clean Certificate.observed_correct
#verify_clean Certificate.encoded_correct

end FormalRV.Compile.CheckedPreparationExecution
