import FormalRV.Compile.Register.Cursor.CursorRebinding
import FormalRV.Compile.FileCertificate.DynamicFileStructure

/-!
# Generated cursor layouts for every reachable branch

This module shows that every reachable branch has a generated cursor layout (`Available`, `matched_all`,
`plan`, `file`). Executed preparations rebind only their destination (`matching`, `matched`); skipped guards
reserve bands while retaining their active source ports (`reserved`).
-/

namespace FormalRV.Compile.CursorReachability

open AddressedPauliMatrix TranslationValidation
open FormalRV.QParamQEC.Syntax (CodeBlock)
open GuardedPreparationCursor (Cursor)

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat} {place : Placement}
  {inventory : List GroundFactor}

def Available (code : CodeBlock) (dataCapacity sourceWidth : Nat)
    (inventory : List GroundFactor) (c : Cursor) : Prop :=
  CursorFreshness.Valid c.ports ∧
    Nonempty (CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory c.ports)

theorem matching
    (hm : PreparationMatch.Atom code decls before source target after)
    (checked : DynamicFileStructure.checkAction code width place inventory target = true)
    (fresh : CursorFreshness.Valid before.ports)
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory
      before.ports) :
    Nonempty (CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory
      after.ports) := by
  cases hm with
  | ordinary ordinary => cases ordinary <;> exact ⟨cursor⟩
  | preparation hk =>
    exact ⟨CursorRebinding.certificate checked cursor hk _ fresh⟩

theorem matched
    (hm : DynamicPreparationMatch.Matched code decls source target before after)
    (checked : DynamicFileStructure.checkAction code width place inventory target = true)
    (ready : Available code dataCapacity sourceWidth inventory before) :
    Available code dataCapacity sourceWidth inventory after := by
  exact ⟨CursorFreshness.matched hm ready.1, ready.2.elim (matching hm checked ready.1)⟩

theorem reserved (ready : Available code dataCapacity sourceWidth inventory before) (count : Nat) :
    Available code dataCapacity sourceWidth inventory
      (DynamicPreparationMatch.reserve before count) := by
  refine ⟨CursorFreshness.skipped ready.1 count, ?_⟩
  obtain ⟨cursor⟩ := ready.2
  exact ⟨⟨cursor.mapping, cursor.resolved, cursor.layout⟩⟩

theorem matched_all
    (hm : List.Forall₂ (DynamicPreparationMatch.Matched code decls source target) before after)
    (checked : DynamicFileStructure.checkAction code width place inventory target = true)
    (ready : ∀ c ∈ before, Available code dataCapacity sourceWidth inventory c) :
    (∀ c ∈ after, Available code dataCapacity sourceWidth inventory c) ∧
      List.Forall₂ (fun b a ↦ Available code dataCapacity sourceWidth inventory b ∧
        Available code dataCapacity sourceWidth inventory a) before after := by
  induction hm with
  | nil => exact ⟨by simp, .nil⟩
  | @cons b a bs as hm ht ih =>
    have hb := ready b List.mem_cons_self
    have ha := matched hm checked hb
    have tail := ih (fun c hc ↦ ready c (List.mem_cons_of_mem b hc))
    exact ⟨fun c hc ↦ by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact tail.1 c hc, .cons ⟨hb, ha⟩ tail.2⟩

theorem plan (p : DynamicReplay.Plan code decls before source target after)
    (checked : DynamicReplaySimulation.LocalLaws (fun _ _ target _ ↦
      DynamicFileStructure.checkAction code width place inventory target = true) p)
    (ready : ∀ c ∈ before, Available code dataCapacity sourceWidth inventory c) :
    (∀ c ∈ after, Available code dataCapacity sourceWidth inventory c) ∧
      DynamicReplaySimulation.LocalLaws (fun b _ _ a ↦
        Available code dataCapacity sourceWidth inventory b ∧
          Available code dataCapacity sourceWidth inventory a) p := by
  induction p with
  | skip _ => exact ⟨ready, trivial⟩
  | leaf hm =>
    induction hm with
    | nil => exact ⟨by simp, .nil⟩
    | @cons b a bs as hm ht ih =>
      cases checked with
      | cons hc hcs =>
        have hb := ready b List.mem_cons_self
        have ha := matched hm hc hb
        have tail := ih hcs (fun c hc ↦ ready c (List.mem_cons_of_mem b hc))
        exact ⟨fun c hc ↦ by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ha
          · exact tail.1 c hc, .cons ⟨hb, ha⟩ tail.2⟩
  | seq left right ihl ihr =>
    have hl := ihl checked.1 ready
    have hr := ihr checked.2 hl.1
    exact ⟨hr.1, hl.2, hr.2⟩
  | guard inside selector ih =>
    have hi := ih checked ready
    refine ⟨?_, hi.2⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hi.1 c hc
    · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hc
      exact reserved (ready old ho) _

theorem atoms_spine (tree : GuardedTargetExecution.Action) :
    (DynamicPreparationMatch.spine tree).flatMap GuardedTargetExecution.atoms =
      GuardedTargetExecution.atoms tree := by
  induction tree <;>
    simp_all [DynamicPreparationMatch.spine, GuardedTargetExecution.atoms]

theorem checks (p : DynamicReplay.Plan code decls before source target after)
    (checked : (target.flatMap GuardedTargetExecution.atoms).all
      (DynamicFileStructure.checkAction code width place inventory) = true) :
    DynamicReplaySimulation.LocalLaws (fun _ _ target _ ↦
      DynamicFileStructure.checkAction code width place inventory target = true) p := by
  induction p with
  | skip _ => trivial
  | @leaf before after source target hm =>
    have hc : DynamicFileStructure.checkAction code width place inventory target = true := by
      simpa [GuardedTargetExecution.atoms] using! checked
    induction hm with
    | nil => exact .nil
    | cons _ _ ih => exact .cons hc ih
  | seq left right ihl ihr =>
    simp only [List.flatMap_append, List.all_append, Bool.and_eq_true] at checked
    exact ⟨ihl checked.1, ihr checked.2⟩
  | guard inside selector ih =>
    apply ih
    simpa [atoms_spine, GuardedTargetExecution.atoms] using! checked

theorem file
    (c : DynamicFileStructure.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (ready : Available c.code dataCapacity sourceWidth inventory
      (DynamicFileStructure.initialCursor environment)) :
    (∀ next ∈ c.replay.after, Available c.code dataCapacity sourceWidth inventory next) ∧
      DynamicReplaySimulation.LocalLaws (fun b _ _ a ↦
        Available c.code dataCapacity sourceWidth inventory b ∧
          Available c.code dataCapacity sourceWidth inventory a) c.replay.plan := by
  apply plan c.replay.plan
  · apply checks
    simpa only [atoms_spine] using! c.actions
  · intro next hn
    simpa only [List.mem_singleton.mp hn] using! ready

#verify_clean atoms_spine
#verify_clean checks
#verify_clean file
#verify_clean matching
#verify_clean matched
#verify_clean reserved
#verify_clean matched_all
#verify_clean plan

end FormalRV.Compile.CursorReachability
