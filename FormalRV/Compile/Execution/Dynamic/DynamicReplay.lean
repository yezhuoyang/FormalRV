import FormalRV.Compile.Execution.Dynamic.DynamicPreparationSimulation

/-!
# Executable replay plans with source destinations

This module defines executable replay plans (`Plan`) that retain each source destination beside its
independently checked target atom. Cursor updates are generated (`updateMatching`, `update`, with
correctness theorems), while physical erasure is exactly the target interpreter (`tracked_erases`,
`Plan.erases`); `related_output`, `Plan.cursors` and `Plan.reservations` state the plan's laws.
-/

namespace FormalRV.Compile.DynamicReplay

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open GuardedPreparationCursor (Cursor)
open GuardedObservation (State)
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (Matched spine cost reserve)

def updateMatching (source : SourceExecution.Action) (target : TargetExecution.Action)
    (before : PreparationMatch.Cursor) : PreparationMatch.Cursor :=
  match source, target with
  | .leaf ctx (.prepMagic species destination), .preparation _ _ _ =>
      { before with ports := before.ports.bind species (ctx.index destination) }
  | .leaf ctx (.meas _ destination), .measurement env protocol =>
      let pair := ExecutionMatch.finalPair env protocol
      { before with records := before.records.bind .c (ctx.index destination) pair }
  | .leaf ctx (.measP _ destination), .measurement env protocol =>
      let pair := ExecutionMatch.finalPair env protocol
      { before with
        records := before.records.bind destination.reg (ctx.index destination.idx) pair }
  | _, _ => before

def update (source : SourceExecution.Action) (target : TargetExecution.Action) (before : Cursor) :
    Cursor :=
  DynamicPreparationMatch.Cursor.ofMatching (updateMatching source target before.matching)

variable {code : CodeBlock}

theorem updateMatching_correct
    (matched : PreparationMatch.Atom code decls before source target after) :
    updateMatching source target before = after := by
  cases matched with
  | ordinary matched => cases matched <;> rfl
  | preparation logical => rfl

theorem update_correct (matched : Matched code decls source target before after) :
    update source target before = after := by
  unfold update
  rw [updateMatching_correct matched]
  rfl

def tracked (leaf : TargetExecution.Action → TargetExecution.Step P)
    (source : SourceExecution.Action) (target : TargetExecution.Action) (state : State P) :
    List (State P) :=
  (leaf target state.physical).map fun physical ↦ ⟨update source target state.cursor, physical⟩

theorem tracked_erases (leaf : TargetExecution.Action → TargetExecution.Step P)
    (source : SourceExecution.Action) (target : TargetExecution.Action) (state : State P) :
    (tracked leaf source target state).map State.physical = leaf target state.physical := by
  simp [tracked, List.map_map, Function.comp_def]

/-- Unlike a proposition-only derivation, this receipt retains the source recipe at runtime. -/
inductive Plan (code : CodeBlock) (decls : List (String × String × Nat)) :
    List Cursor → SourceExecution.Action → List Action → List Cursor → Type where
  | skip (before) : Plan code decls before .skip [] before
  | leaf {before after source target}
      (matched : List.Forall₂ (Matched code decls source target) before after) :
      Plan code decls before source [.atom target] after
  | seq {before middle after first second left right}
      (a : Plan code decls before first left middle)
      (b : Plan code decls middle second right after) :
      Plan code decls before (.seq first second) (left ++ right) after
  | guard {before taken} {ctx : Instrument.Context} {site : CSite} {body target pair}
      (inside : Plan code decls before body (spine target) taken)
      (selector : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair) :
      Plan code decls before (.guard ctx site body) [.guard [pair] target]
        (taken ++ before.map (fun c ↦ reserve c (GuardedExecutionSimulation.reservations target)))

theorem Plan.derivation (plan : Plan code decls before source target after) :
    DynamicPreparationMatch.Derivation code decls before source target after := by
  induction plan with
  | skip before => exact .skip before
  | leaf matched => exact .leaf matched
  | seq a b ha hb => exact .seq ha hb
  | guard inside selector hi => exact .guard hi selector

def Plan.run (leaf : TargetExecution.Action → TargetExecution.Step P) :
    Plan code decls before source target after → State P → List (State P)
  | .skip _, state => [state]
  | @Plan.leaf _ _ _ _ source target _, state => tracked leaf source target state
  | .seq first second, state => (first.run leaf state).flatMap (second.run leaf)
  | @Plan.guard _ _ _ _ _ _ _ target pair inside _, state =>
      if state.physical.outcomes pair then inside.run leaf state
      else [state.reserve (GuardedExecutionSimulation.reservations target)]

private theorem target_run_append (leaf : TargetExecution.Action → TargetExecution.Step P)
    (left right : List Action) (state : TargetExecution.State P) :
    GuardedTargetExecution.run leaf (GuardedTargetExecution.sequence (left ++ right)) state =
      (GuardedTargetExecution.run leaf (GuardedTargetExecution.sequence left) state).flatMap
        (GuardedTargetExecution.run leaf (GuardedTargetExecution.sequence right)) := by
  induction left generalizing state with
  | nil => simp [GuardedTargetExecution.sequence, GuardedTargetExecution.run]
  | cons head tail ih =>
      simp only [List.cons_append, GuardedTargetExecution.sequence, GuardedTargetExecution.run,
        List.flatMap_assoc]
      exact congrArg (List.flatMap · (GuardedTargetExecution.run leaf head state)) (funext ih)

theorem target_run_spine (leaf : TargetExecution.Action → TargetExecution.Step P)
    (target : Action) (state : TargetExecution.State P) :
    GuardedTargetExecution.run leaf (GuardedTargetExecution.sequence (spine target)) state =
      GuardedTargetExecution.run leaf target state := by
  induction target generalizing state with
  | skip => rfl
  | atom target => simp [spine, GuardedTargetExecution.sequence, GuardedTargetExecution.run]
  | seq first second ih₁ ih₂ =>
      simp only [spine, target_run_append, ih₁, GuardedTargetExecution.run]
      exact congrArg (List.flatMap · (GuardedTargetExecution.run leaf first state)) (funext ih₂)
  | guard pairs body ih =>
      simp [spine, GuardedTargetExecution.sequence, GuardedTargetExecution.run]

/-- Source-aware bookkeeping never changes a physical outcome, including skipped nested guards. -/
theorem Plan.erases (plan : Plan code decls before source target after)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : State P) :
    (plan.run leaf state).map State.physical =
      GuardedTargetExecution.run leaf (GuardedTargetExecution.sequence target) state.physical := by
  induction plan generalizing state with
  | skip before => rfl
  | leaf matched =>
      simpa [Plan.run, GuardedTargetExecution.sequence, GuardedTargetExecution.run]
        using tracked_erases leaf _ _ state
  | seq first second ih₁ ih₂ =>
      simp only [Plan.run, List.map_flatMap, target_run_append]
      simp_rw [ih₂]
      rw [← List.flatMap_map, ih₁]
  | guard inside selector ih =>
      simp only [Plan.run, GuardedTargetExecution.sequence, GuardedTargetExecution.run,
        List.flatMap_singleton', List.all_cons, List.all_nil, Bool.and_true]
      split
      · simpa only [target_run_spine] using ih state
      · rfl

private theorem related_output (h : List.Forall₂ R before after) (hx : x ∈ before) :
    ∃ y ∈ after, R x y := by
  induction h with
  | nil => simp at hx
  | @cons a b as bs hab ht ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, hab⟩
      · obtain ⟨y, hy, hr⟩ := ih hx
        exact ⟨y, List.mem_cons_of_mem b hy, hr⟩

/-- Every executed branch uses a cursor certified at this program point. -/
theorem Plan.cursors (plan : Plan code decls before source target after)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : State P)
    (hs : state.cursor ∈ before) :
    ∀ next ∈ plan.run leaf state, next.cursor ∈ after := by
  induction plan generalizing state with
  | skip before => simpa [Plan.run] using hs
  | @leaf before after source target matched =>
      obtain ⟨out, ho, hm⟩ := related_output matched hs
      intro next hn
      obtain ⟨physical, hp, rfl⟩ := List.mem_map.mp hn
      exact (update_correct hm) ▸ ho
  | seq first second ih₁ ih₂ =>
      intro next hn
      obtain ⟨middle, hm, hn⟩ := List.mem_flatMap.mp hn
      exact ih₂ middle (ih₁ state hs middle hm) next hn
  | guard inside selector ih =>
      intro next hn
      simp only [Plan.run] at hn
      split at hn
      · exact List.mem_append_left _ (ih state hs next hn)
      · have he := List.mem_singleton.mp hn
        subst next
        exact List.mem_append_right _ (List.mem_map.mpr ⟨state.cursor, hs, rfl⟩)

theorem Plan.reservations (plan : Plan code decls [before] source target after)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : State P)
    (hs : state.cursor = before) :
    ∀ next ∈ plan.run leaf state, next.cursor.reserved = before.reserved + cost target := by
  have hc := plan.derivation.reserved before.reserved (by simp)
  intro next hn
  exact hc next.cursor (plan.cursors leaf state (by simp [hs]) next hn)

#verify_clean update_correct
#verify_clean tracked_erases
#verify_clean Plan.derivation
#verify_clean Plan.run
#verify_clean target_run_spine
#verify_clean Plan.erases
#verify_clean Plan.cursors
#verify_clean Plan.reservations

end FormalRV.Compile.DynamicReplay
