import FormalRV.Compile.Lowering.Walk.Effect.EffectInference
import FormalRV.Compile.Target.SparseReplayCoverage

/-!
# Source effects under sparse replay

Source effect inference applies to sparse replay as well as dense composition. This module proves the order
facts of `covers` (`covers_iff`, `covers_refl`, `covers_trans`, `covers_join`), that reservation gaps preserve
bindings (`reserve`), and that the computed source summary bounds every expanded branch at every loop count
and call depth (`sequence`, `expandBody`, `expanded`, `replay`). `inferred` therefore supplies the
preservation facts of sparse accepted lowering, so loop re-entry does not require a separate preservation
premise.
-/

namespace FormalRV.Compile.SparseSourceEffects

open FormalRV.QParamPPM
open GuardedPreparationCursor (Cursor)
open SourceEffects
open EffectInference (covers lookup)

theorem covers_iff (large small : Flags) : covers large small = true ↔
    (large.ports = false → small.ports = false) ∧
    (large.c = false → small.c = false) ∧ (large.m = false → small.m = false) := by
  cases large with | mk lp lc lm =>
    cases small with | mk sp sc sm =>
      cases lp <;> cases lc <;> cases lm <;> cases sp <;> cases sc <;> cases sm <;>
        simp [covers]

theorem covers_refl (flags : Flags) : covers flags flags = true :=
  (covers_iff _ _).mpr ⟨id, id, id⟩

theorem covers_empty (flags : Flags) : covers flags {} = true := by simp [covers]

theorem covers_trans (first : covers large middle = true) (second : covers middle small = true) :
    covers large small = true := by
  obtain ⟨ap, ac, am⟩ := EffectInference.covers_fields first
  obtain ⟨bp, bc, bm⟩ := EffectInference.covers_fields second
  exact (covers_iff _ _).mpr ⟨fun h ↦ bp (ap h), fun h ↦ bc (ac h), fun h ↦ bm (am h)⟩

theorem covers_join (large a b : Flags) :
    covers large (a.join b) = true ↔ covers large a = true ∧ covers large b = true := by
  simp only [covers_iff, Flags.join, Bool.or_eq_false_iff]
  constructor
  · rintro ⟨hp, hc, hm⟩
    exact ⟨⟨fun h ↦ (hp h).1, fun h ↦ (hc h).1, fun h ↦ (hm h).1⟩,
      ⟨fun h ↦ (hp h).2, fun h ↦ (hc h).2, fun h ↦ (hm h).2⟩⟩
  · rintro ⟨⟨ap, ac, am⟩, ⟨bp, bc, bm⟩⟩
    exact ⟨fun h ↦ ⟨ap h, bp h⟩, fun h ↦ ⟨ac h, bc h⟩, fun h ↦ ⟨am h, bm h⟩⟩

theorem covers_left (a b : Flags) : covers (a.join b) a = true :=
  ((covers_join _ _ _).mp (covers_refl (a.join b))).1

theorem covers_right (a b : Flags) : covers (a.join b) b = true :=
  ((covers_join _ _ _).mp (covers_refl (a.join b))).2

theorem sequence (handlers : String → Flags) (flags : Flags)
    (actions : List SourceExecution.Action)
    (bounded : ∀ a ∈ actions, covers flags (action handlers a) = true) :
    covers flags (action handlers (SourceExecution.sequence actions)) = true := by
  induction actions with
  | nil => exact covers_empty flags
  | cons head tail ih =>
      exact (covers_join _ _ _).mpr ⟨bounded head (by simp),
        ih (fun a ha ↦ bounded a (by simp [ha]))⟩

theorem expandBody (handlers : String → Flags) (calls : SourceExecution.CallExpansion)
    (bounded : ∀ ctx name args placement,
      covers (handlers name) (action handlers (calls ctx name args placement)) = true)
    (ctx : Instrument.Context) (program : QParamPPMAST) :
    covers (body handlers program)
      (action handlers (SourceExecution.expandBody calls ctx program)) = true := by
  induction program generalizing ctx with
  | nop => exact covers_refl _
  | app first second ihFirst ihSecond =>
      exact (covers_join _ _ _).mpr
        ⟨covers_trans (covers_left _ _) (ihFirst ctx),
          covers_trans (covers_right _ _) (ihSecond ctx)⟩
  | cond site inside ih | condNot site inside ih => exact ih ctx
  | embed offset inside ih => exact ih _
  | ite predicate first second ihFirst ihSecond =>
      simp only [SourceExecution.expandBody]
      split
      · exact covers_trans (covers_left _ _) (ihFirst ctx)
      · exact covers_trans (covers_right _ _) (ihSecond ctx)
  | forRange name lo hi inside ih | forRangeH name lo hi inside ih =>
      apply sequence
      intro a member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact ih _
  | forRangeDown name hi inside ih =>
      apply sequence
      intro a member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact ih _
  | call name args placement => exact bounded ctx name args placement
  | gate _ | rot _ | meas _ _ | measP _ _ | frameP _ | frameC _ | prepMagic _ _
  | ppmRot _ _ _ _ _ _ _ _ | parityC _ _ _ _ _ | prepAutoCcz _ =>
      exact covers_refl _

theorem expanded (table : EffectInference.Table)
    (checked : EffectInference.check gadgets table = true)
    (fuel : Nat) (ctx : Instrument.Context) (program : QParamPPMAST) :
    covers (body (lookup table) program)
      (action (lookup table) (SourceExecution.expand gadgets fuel ctx program)) = true := by
  induction fuel generalizing ctx program with
  | zero => exact expandBody _ _ (by intros; exact covers_empty _) ctx program
  | succ fuel ih =>
      apply expandBody
      intro caller name args placement
      cases resolved : gadgets.find? (fun g ↦ g.name == name) with
      | none => exact covers_empty _
      | some gadget =>
          dsimp only
          split
          · have member := List.mem_of_find?_eq_some resolved
            have selected := List.find?_some (p := fun g : PPMGadget ↦ g.name == name) resolved
            have equal : gadget.name = name := beq_iff_eq.mp selected
            have bound := List.all_eq_true.mp checked gadget member
            exact covers_trans (by simpa only [equal] using! bound) (ih _ _)
          · exact covers_empty _

theorem reserve (effects : Flags) (before : List Cursor) (amount : Cursor → Nat) :
    Branches effects before (before.map (SparseReplay.advance amount)) := by
  intro output member
  obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
  exact ⟨input, inputMember, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem replay (handlers : String → Flags)
    (d : SparseReplay.Derivation code decls before source target after) :
    Branches (action handlers source) before after := by
  induction d with
  | skip => exact Branches.refl _ _
  | leaf matched => exact (reserve _ _ _).trans (SourceEffects.atoms handlers matched)
  | seq first second ihFirst ihSecond => exact ihFirst.join_left.trans ihSecond.join_right
  | guard inside selector ih =>
      intro output member
      rcases List.mem_append.mp member with member | member
      · exact ih output member
      · exact reserve _ _ _ output member

/-- Sparse accepted lowering supplies its own inferred preservation facts. -/
theorem inferred (d : SparseReplay.Derivation code decls before
    (SourceExecution.expand gadgets fuel ctx program) target after) :
    Branches (body (lookup (EffectInference.infer gadgets)) program) before after :=
  EffectInference.branches_weaken (replay _ d)
    (expanded _ (EffectInference.infer_checked gadgets) fuel ctx program)

#verify_clean covers_iff
#verify_clean covers_refl
#verify_clean covers_empty
#verify_clean covers_trans
#verify_clean covers_join
#verify_clean covers_left
#verify_clean covers_right
#verify_clean sequence
#verify_clean expandBody
#verify_clean expanded
#verify_clean reserve
#verify_clean replay
#verify_clean inferred

end FormalRV.Compile.SparseSourceEffects
