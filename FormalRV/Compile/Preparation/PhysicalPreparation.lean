import FormalRV.Compile.Preparation.CheckedPreparationExecution
import FormalRV.Compile.Preparation.PreparationTrace
import FormalRV.Compile.Execution.ExecutionObservation
import FormalRV.Compile.Preparation.PreparationProjectedExecution

/-!
# Physical preparation receipts with branch probabilities

Physical preparation receipts retain the logical simulation and also certify its probability
interpretation. In `Evidence`, every delivered resource uses an isometric encoder
(`Evidence.delivery_trace`), and the final observation has a checked Gram equation on the actual
parent codespaces, so it cannot conceal an incorrectly scaled physical branch. `Evidence.correct`
retains each physical branch weight and every event on the source-visible C and M records
(`eventWeight_observe`), for arbitrary input operators. All evidence consists of finite operator
equations.
-/

namespace FormalRV.Compile.PhysicalPreparation

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)
open PreparationExecution (Ports DeliveryModel delivery)
open ObservedPreparationExecution (LogicalModel Kraus observeState)
open EncodingIsometry (encodeDensity)
open ExecutionObservation (eventWeight)

variable {source : SourceFile} {target : File} {environment : Environment}
  {width logicalWidth : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}

structure Evidence
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (logical : LogicalModel (Fin (2 ^ logicalWidth)))
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth))) where
  compatible : PreparationProjectedExecution.Compatible
    (AddressedExecution.checks c.code width place inventory)
    logical (AddressedExecution.model width place) c.code target.mergedDecls services observations
      c.matched
  servicesValid : ∀ action ∈ c.instructions,
    PreparationMatch.DeliveryLaws c.code width place inventory services action
  servicesNormalized : ∀ action ∈ c.instructions,
    PreparationTrace.DeliveryNormalized services action
  encoding : PreparationInitial.EncodingCertificate c.code width logicalWidth place inventory
  initialObservation : PreparationInitial.Certificate
    (observations (CheckedPreparationExecution.initialCursor environment).ports) encoding.matrix
  finalObservation : PreparationTrace.GramCertificate (observations c.after.ports)
    (AddressedExecution.checks c.code width place inventory)

theorem Evidence.delivery_trace
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (logical : LogicalModel (Fin (2 ^ logicalWidth)))
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : Evidence c logical services observations)
    (species : MagicSpecies) (family : String) (band : TargetExecution.Pair)
    (h : TargetExecution.Action.preparation species family band ∈ c.instructions)
    (ρ : Density width) :
    Matrix.trace ((services species family band).targetChannel ρ) = Matrix.trace ρ :=
  PreparationTrace.carrier_trace _ (e.servicesNormalized _ h) ρ

theorem eventWeight_observe
    (observation : Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (records : ExecutionSimulation.Records) (initial : CReg → Nat → Bool)
    (outputs : List (TargetExecution.State (Density width)))
    (h : ∀ state ∈ outputs, Matrix.trace (observation.run state.quantum) =
      Matrix.trace state.quantum)
    (event : (CReg → Nat → Bool) → Bool) :
    eventWeight event (outputs.map (observeState observation records initial)) =
      eventWeight event (outputs.map (ExecutionSimulation.observe records initial)) := by
  unfold eventWeight
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro state hs
  simp only [Function.comp_apply, observeState, ObservedPreparationExecution.liftState]
  change (if event (ExecutionSimulation.observe records initial state).records then
      Matrix.trace (observation.run state.quantum) else 0) = _
  rw [h state hs]
  rfl

/-- The same execution theorem now retains each physical branch weight and every event on
source-visible C/M records. Arbitrary input operators include all mixed and entangled states. -/
theorem Evidence.correct
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (logical : LogicalModel (Fin (2 ^ logicalWidth)))
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : Evidence c logical services observations)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density logicalWidth) : e.encoding.matrix.conjTranspose * e.encoding.matrix = 1 ∧
      Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan c.code) + c.code.k = c.code.n ∧
      CodeRankCertificate.SignedConsistent c.code ∧
      ∃ outputs,
        TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model width place) c.code
          (delivery services))
          target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          target.body { quantum := encodeDensity e.encoding.matrix ρ, outcomes := outcomes } =
          .ok outputs ∧
        Instrument.eval (ObservedPreparationExecution.sourceLeaf logical) source.gadgets callFuel
          (CheckedExecution.sourceContext environment) c.body { quantum := ρ, records := initial } =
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
  have hobs : observeState
    (observations (CheckedPreparationExecution.initialCursor environment).ports)
      (CheckedPreparationExecution.initialCursor environment).records initial
      { quantum := encodeDensity e.encoding.matrix ρ, outcomes := outcomes } =
        { quantum := ρ, records := initial } := by
    change ({ quantum := ((observations
      (CheckedPreparationExecution.initialCursor environment).ports).run
        (encodeDensity e.encoding.matrix ρ)), records := initial } :
          Instrument.State (Density logicalWidth)) = _
    rw [e.initialObservation.correct]
  obtain ⟨outputs, ht, hl, hv⟩ := PreparationProjectedExecution.execution_correct logical c.code
    target.mergedDecls width place inventory services observations initial source.gadgets
    target.gadgets
    (CheckedExecution.sourceContext environment) (CheckedExecution.targetContext environment)
    c.body target.body callFuel callFuel syntaxBudget c.instructions c.expanded
    (CheckedPreparationExecution.initialCursor environment) c.after c.matched e.compatible
    c.operators e.servicesValid
      { quantum := encodeDensity e.encoding.matrix ρ, outcomes := outcomes }
    (e.encoding.codespace ρ)
  rw [hobs] at hl
  have htrace : ∀ state ∈ outputs,
      Matrix.trace ((observations c.after.ports).run state.quantum) =
      Matrix.trace state.quantum := by
    intro state hstate
    apply e.finalObservation.preserves state.quantum
    intro S hS
    exact (hv state hstate S hS).1
  exact ⟨e.encoding.isometry, c.rank.rank_correct, c.rank.signed_consistent,
    outputs, ht, hl, hv, htrace,
    eventWeight_observe _ c.after.records initial outputs htrace⟩

#verify_clean Evidence.delivery_trace
#verify_clean eventWeight_observe
#verify_clean Evidence.correct

end FormalRV.Compile.PhysicalPreparation


