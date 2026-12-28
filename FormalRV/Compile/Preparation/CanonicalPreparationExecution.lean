import FormalRV.Compile.Preparation.PhysicalPreparation
import FormalRV.Compile.Preparation.CanonicalPreparation
import FormalRV.Compile.Preparation.PreparationDeliveryLayout
import FormalRV.Compile.Preparation.PreparationOutput

/-!
# Preparation execution with the canonical logical register

This module runs preparation execution with the caller's canonical logical register interpretation.
`Evidence` combines the physical preparation evidence with the canonical source check, declared
input, exact code encoder, delivery layout and output certificates. Source Pauli factors and one- or
three-qubit reset ports depend only on source indices. Every declared data input is covered, even if
unused (`Evidence.declared_input`), and the physical receipt retains branch probabilities:
`Evidence.correct` states that canonical source output and records agree with the observed physical
execution. The service and output observation layouts require their own explicit finite witnesses.
-/

namespace FormalRV.Compile.CanonicalPreparationExecution

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)
open PreparationExecution (Ports DeliveryModel delivery)
open ObservedPreparationExecution (Kraus observeState)
open EncodingIsometry (encodeDensity)
open ExecutionObservation (eventWeight)

variable {source : SourceFile} {target : File} {environment : Environment}
  {width logicalWidth dataCapacity : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}

structure Evidence
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (dataCapacity logicalWidth : Nat)
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth))) where
  physical : PhysicalPreparation.Evidence c (CanonicalPreparation.model dataCapacity logicalWidth)
    services observations
  sourceChecked : CanonicalPreparation.check dataCapacity logicalWidth
    (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
      c.body) = true
  input : CanonicalInput.Certificate source c.code environment width logicalWidth dataCapacity
    place inventory physical.encoding.witness
  codeEncoder : ExactCodeEncoder.Certificate c.code
  deliveryLayout : ∀ species family band,
    TargetExecution.Action.preparation species family band ∈ c.instructions →
      PreparationDeliveryLayout.Certificate c.code width place inventory species family band
        (services species family band) codeEncoder
  output : PreparationOutput.Certificate c.code width logicalWidth dataCapacity place inventory
    c.after.ports (observations c.after.ports)

theorem Evidence.declared_input
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : Evidence c dataCapacity logicalWidth services observations) :
    ∃ declaredWidth, source.progQubits = some declaredWidth ∧ 0 < c.code.k ∧
      environment.dataOffset + declaredWidth.eval environment.vars environment.arrays ≤
        dataCapacity ∧ dataCapacity ≤ logicalWidth := by
  obtain ⟨declaredWidth, hw⟩ := e.input.header
  exact ⟨declaredWidth, hw, e.input.header_bounds hw⟩

/-- Canonical source quantum output and records agree with the observed physical execution,
and observing the final code blocks preserves each branch and every record-event weight. -/
theorem Evidence.correct
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : Evidence c dataCapacity logicalWidth services observations)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density logicalWidth) :
    e.physical.encoding.matrix.conjTranspose * e.physical.encoding.matrix = 1 ∧
      Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.code) + c.code.k = c.code.n ∧
      CodeRankCertificate.SignedConsistent c.code ∧
      ∃ outputs,
        TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model width place) c.code
          (delivery services))
          target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          target.body
          { quantum := encodeDensity e.physical.encoding.matrix ρ
            outcomes := outcomes } = .ok outputs ∧
        Instrument.eval (CanonicalPreparation.sourceLeaf dataCapacity logicalWidth)
          source.gadgets callFuel (CheckedExecution.sourceContext environment) c.body
          { quantum := ρ, records := initial } =
            .ok (outputs.map (observeState (observations c.after.ports) c.after.records initial)) ∧
        ExecutionSimulation.Valid (AddressedExecution.GlobalSpace c.code width place inventory)
          outputs ∧
        (∀ state ∈ outputs, Matrix.trace ((observations c.after.ports).run state.quantum) =
          Matrix.trace state.quantum) ∧
        (∀ event : (CReg → Nat → Bool) → Bool,
          eventWeight event (outputs.map
          (observeState (observations c.after.ports) c.after.records initial)) =
            eventWeight event (outputs.map
            (ExecutionSimulation.observe c.after.records initial))) := by
  have result := e.physical.correct c (CanonicalPreparation.model dataCapacity logicalWidth)
    services observations initial outcomes ρ
  rw [CanonicalPreparation.eval_correct dataCapacity logicalWidth source.gadgets callFuel
    (CheckedExecution.sourceContext environment) c.body e.sourceChecked] at result
  exact result

#verify_clean Evidence.declared_input
#verify_clean Evidence.correct

end FormalRV.Compile.CanonicalPreparationExecution
