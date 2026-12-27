import FormalRV.Compile.Register.Cursor.CursorPreparationReplay
import FormalRV.Compile.FileCertificate.CursorReachability

/-!
# Quantum local laws from finite checks and reachable cursors

This module generates the quantum local laws (`Law`) of cursor replay from finite source/target checks and
reachable cursors (`matching`, `matched`, `plan`). No per-leaf quantum model or channel equation is supplied
by the caller.
-/

namespace FormalRV.Compile.CursorReplayLocals

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open AddressedPauliMatrix TranslationValidation DynamicPreparationMatch
open DynamicPreparationSimulation (AtCursor)

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {place : Placement}
  (layout : layoutValid width code.n place inventory = true)
  (block : CertifiedCodeBlock.Certificate code) (initial : CReg → Nat → Bool)

def Law (before : GuardedPreparationCursor.Cursor) (source : SourceExecution.Action)
    (target : TargetExecution.Action) (after : GuardedPreparationCursor.Cursor) : Prop :=
  GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth)
    (GuardedObservation.observe
      (CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
        layout block) initial)
    (AtCursor (AddressedExecution.GlobalSpace code width place inventory) before)
    (AtCursor (AddressedExecution.GlobalSpace code width place inventory) after) source
    (DynamicReplay.tracked
      (TargetExecution.densityLeaf (AddressedExecution.model width place) code
        (InventoryDeliveryModel.delivery layout block)) source target)

theorem matching (matched : PreparationMatch.Atom code decls before source target after)
    (sourceBounds : CanonicalPreparation.check dataCapacity sourceWidth source = true)
    (checked : DynamicFileStructure.checkAction code width place inventory target = true)
    (ready : CursorReachability.Available code dataCapacity sourceWidth inventory
      (Cursor.ofMatching before)) :
    Law (dataCapacity := dataCapacity) (sourceWidth := sourceWidth) layout block initial
      (Cursor.ofMatching before) source target (Cursor.ofMatching after) := by
  obtain ⟨fresh, ⟨cursor⟩⟩ := ready
  cases matched with
  | ordinary matched =>
    have hc : AddressedExecution.checkExecutionAction code width place inventory target = true := by
      cases matched <;> exact checked
    exact CursorOrdinaryReplay.correct cursor layout block matched sourceBounds hc initial
      (InventoryDeliveryModel.delivery layout block)
  | preparation hk =>
    apply CursorPreparationReplay.correct cursor layout block checked fresh
    exact (CanonicalPreparation.carrier_available _ _ _ _).mp sourceBounds

theorem matched (hm : Matched code decls source target before after)
    (sourceBounds : CanonicalPreparation.check dataCapacity sourceWidth source = true)
    (checked : DynamicFileStructure.checkAction code width place inventory target = true)
    (ready : CursorReachability.Available code dataCapacity sourceWidth inventory before) :
    Law (dataCapacity := dataCapacity) (sourceWidth := sourceWidth) layout block initial
      before source target after :=
  matching layout block initial hm sourceBounds checked ready

theorem plan (p : DynamicReplay.Plan code decls before source target after)
    (sourceBounds : CanonicalPreparation.check dataCapacity sourceWidth source = true)
    (checked : (target.flatMap GuardedTargetExecution.atoms).all
      (DynamicFileStructure.checkAction code width place inventory) = true)
    (ready : ∀ c ∈ before, CursorReachability.Available code dataCapacity sourceWidth inventory c) :
    DynamicReplaySimulation.LocalLaws
      (Law (dataCapacity := dataCapacity) (sourceWidth := sourceWidth) layout block initial) p := by
  induction p with
  | skip _ => trivial
  | @leaf before after source target hm =>
    have hc : DynamicFileStructure.checkAction code width place inventory target = true := by
      simpa [GuardedTargetExecution.atoms] using! checked
    induction hm with
    | nil => exact .nil
    | @cons b a bs rest hm ht ih =>
      exact .cons
        (matched layout block initial hm sourceBounds hc (ready b List.mem_cons_self))
        (ih (fun c hc ↦ ready c (List.mem_cons_of_mem b hc)))
  | seq left right ihl ihr =>
    simp only [CanonicalPreparation.check, Bool.and_eq_true] at sourceBounds
    simp only [List.flatMap_append, List.all_append, Bool.and_eq_true] at checked
    have middle := (CursorReachability.plan left
      (CursorReachability.checks left checked.1) ready).1
    exact ⟨ihl sourceBounds.1 checked.1 ready, ihr sourceBounds.2 checked.2 middle⟩
  | guard inside selector ih =>
    apply ih sourceBounds
    · simpa [CursorReachability.atoms_spine, GuardedTargetExecution.atoms] using! checked
    · exact ready

#verify_clean plan
#verify_clean matching
#verify_clean matched

end FormalRV.Compile.CursorReplayLocals
