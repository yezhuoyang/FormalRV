import FormalRV.Compile.Register.Cursor.CursorSourceActions

/-!
# Source execution commuting with the cursor observation

Canonical source execution commutes with the generated cursor observation for every matched measurement, Pauli
frame and conditional frame (`leaf_natural`, `run_natural`, `atom_correct`). Only finite source bounds and
independent factor matching are supplied; the quantum product equations are derived.
-/

namespace FormalRV.Compile.CursorOrdinarySemantics

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open CursorRegister AddressedPauliMatrix TranslationValidation
open ObservedPreparationExecution (liftState)

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {ports : PreparationExecution.Ports} {place : Placement}

theorem leaf_natural
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (ctx : Instrument.Context)
    (program : QParamPPMAST) (factors : List PFactorS) (target : List GroundFactor)
    (hf : ExecutionEncoding.leafFactors program = some factors)
    (hs : CanonicalPreparation.checkLeaf dataCapacity sourceWidth ctx program = true)
    (ht : ExecutionMatch.groundSource code ports.addressing ctx factors = some target)
    (state : Instrument.State (Density width)) :
    CanonicalPreparation.sourceLeaf dataCapacity sourceWidth ctx program
        (liftState (observation c h block) state) =
      (ExecutionLaws.sourceLeaf (AddressedExecution.model width place) code ports.addressing
        ctx program state).map (List.map (liftState (observation c h block))) := by
  have hw : (CanonicalSourceExecution.sourceWords dataCapacity sourceWidth ctx factors).isSome =
      true := by
    cases program <;> simp_all [ExecutionEncoding.leafFactors, CanonicalPreparation.checkLeaf]
  obtain ⟨words, hw⟩ := Option.isSome_iff_exists.mp hw
  have hc := CursorSourceActions.compatible c h block ctx program factors words target hf hw ht
  have he := ObservedPreparationExecution.ordinaryLeaf_natural
    (CanonicalPreparation.model dataCapacity sourceWidth) (AddressedExecution.model width place)
    code ports (observation c h block) ctx program hc state
  rw [CanonicalPreparation.checkLeaf_sound dataCapacity sourceWidth ctx program hs] at he
  exact he

theorem run_natural
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code)
    (matched : ExecutionMatch.Atom code decls ports.addressing before program target after)
    (hs : CanonicalPreparation.check dataCapacity sourceWidth program = true)
    (state : Instrument.State (Density width)) :
    SourceExecution.run (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth) program
        (liftState (observation c h block) state) =
      (SourceExecution.run (ExecutionLaws.sourceLeaf (AddressedExecution.model width place)
        code ports.addressing) program state).map
          (List.map (liftState (observation c h block))) := by
  cases matched with
  | @meas ctx qubit destination environment protocol hp hf hr =>
      exact leaf_natural c h block ctx (.meas qubit destination) _ _ rfl hs hf state
  | @measP ctx factors destination environment protocol hp hf hr =>
      exact leaf_natural c h block ctx (.measP factors destination) _ _ rfl hs hf state
  | @rotation ctx negative factors exponent magic ancLo ancHi bitLo bitHi request hf hm =>
      exact leaf_natural c h block ctx
        (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi) _ _ rfl hs hf state
  | @frame ctx factors target hf =>
      exact leaf_natural c h block ctx (.frameP factors) _ _ rfl hs hf state
  | @conditional guardContext site frameContext factors pair target selector hf =>
      simp only [SourceExecution.run]
      have hrec : (liftState (observation c h block) state).records = state.records := rfl
      rw [hrec]
      split
      · exact leaf_natural c h block frameContext (.frameP factors) _ _ rfl hs hf state
      · rfl

theorem atom_correct
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code)
    (matched : ExecutionMatch.Atom code decls ports.addressing before program target after)
    (sourceBounds : CanonicalPreparation.check dataCapacity sourceWidth program = true)
    (quantum : AddressedExecution.checkExecutionAction code width place inventory target = true)
    (initial : CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair → TargetExecution.Step (Density width))
    (state : TargetExecution.State (Density width))
    (valid : AddressedExecution.GlobalSpace code width place inventory state.quantum) :
    SourceExecution.run (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth) program
        (ObservedPreparationExecution.observeState (observation c h block) before initial state) =
      .ok ((TargetExecution.densityLeaf (AddressedExecution.model width place) code delivery
        target state).map
          (ObservedPreparationExecution.observeState (observation c h block) after initial)) ∧
      ∀ next ∈ TargetExecution.densityLeaf (AddressedExecution.model width place) code delivery
        target state, AddressedExecution.GlobalSpace code width place inventory next.quantum := by
  have he := ExecutionLaws.Atom.correct code decls ports.addressing width place inventory initial
    delivery matched quantum state valid
  simp only [TargetExecution.run, List.flatMap_singleton'] at he
  have hn := run_natural c h block matched sourceBounds
    (ExecutionSimulation.observe before initial state)
  rw [he.1] at hn
  exact ⟨by simpa only [Except.map, List.map_map] using! hn, he.2⟩

#verify_clean leaf_natural
#verify_clean run_natural
#verify_clean atom_correct

end FormalRV.Compile.CursorOrdinarySemantics
