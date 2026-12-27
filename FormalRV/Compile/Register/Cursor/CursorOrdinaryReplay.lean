import FormalRV.Compile.Register.Cursor.CursorOrdinarySemantics
import FormalRV.Compile.Register.Cursor.CursorObservationFamily
import FormalRV.Compile.Execution.Dynamic.DynamicReplaySimulation

/-!
# Ordinary local replay with the cursor observation

This module proves `correct`, the ordinary local replay law with the canonical source algebra and the
generated address-indexed quantum observation. The postcondition uses the actual newest record binding.
-/

namespace FormalRV.Compile.CursorOrdinaryReplay

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open AddressedPauliMatrix TranslationValidation
open DynamicPreparationSimulation (AtCursor)

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {place : Placement} {before : GuardedPreparationCursor.Cursor}

theorem correct
    (c : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory before.ports)
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code)
    (matched : ExecutionMatch.Atom code decls before.addressing before.records
      program target records)
    (sourceBounds : CanonicalPreparation.check dataCapacity sourceWidth program = true)
    (quantum : AddressedExecution.checkExecutionAction code width place inventory target = true)
    (initial : CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
      TargetExecution.Step (Density width)) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth)
      (GuardedObservation.observe
        (CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
          h block) initial)
      (AtCursor (AddressedExecution.GlobalSpace code width place inventory) before)
      (AtCursor (AddressedExecution.GlobalSpace code width place inventory)
        { before with records := records }) program
      (DynamicReplay.tracked
        (TargetExecution.densityLeaf (AddressedExecution.model width place) code delivery)
          program target) := by
  intro state hs
  rcases state with ⟨cursor, physical⟩
  obtain ⟨heq, valid⟩ := hs
  change cursor = before at heq
  subst cursor
  have hm : DynamicPreparationMatch.Matched code decls program target before
      { before with records := records } := .ordinary matched
  have hu := DynamicReplay.update_correct hm
  have he := CursorOrdinarySemantics.atom_correct c h block matched sourceBounds quantum
    initial delivery physical valid
  have ho := CursorObservationFamily.exact c h block
  change CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
    h block before.addressing = CursorRegister.observation c h block at ho
  constructor
  · simpa only [GuardedObservation.observe, DynamicReplay.tracked, hu, List.map_map,
      Function.comp_def, ho] using! he.1
  · intro next hn
    obtain ⟨output, hm, rfl⟩ := List.mem_map.mp hn
    exact ⟨hu, he.2 output hm⟩

#verify_clean correct

end FormalRV.Compile.CursorOrdinaryReplay
