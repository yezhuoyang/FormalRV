import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalCorrect
import FormalRV.Compile.Target.SparseReplayRefinement

/-!
# Hierarchical lowering with sparse incoming reservations

This module treats accepted hierarchical lowering with sparse incoming reservations. `SparseInvariant` keeps
the existing exact compiler invariant for a shadow cursor at the static allocation boundary (`staticCursor`);
actual active ports and records are unchanged (`sparse_invariant`, `sparse_invariants`). `sparse_correct` and
`sparse_compilation` construct a canonical sparse replay, its return invariant and the intermediate sparse
histories.
-/

namespace FormalRV.Compile.HierarchicalLowering

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open LocalLowering (Config State Invariant)
open GuardedPreparationCursor (Cursor)

def staticCursor (env : Environment) (state : State) (cursor : Cursor) : Cursor :=
  { cursor with reserved := env.eval state.bindings.next }

structure SparseInvariant (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (state : State) (cursor : Cursor) : Prop where
  bound : cursor.reserved ≤ env.eval state.bindings.next
  exact : Invariant cfg env ctx state (staticCursor env state cursor)

theorem sparse_invariant (valid : Invariant cfg env ctx state shadow)
    (related : SparseReplay.Below actual shadow) : SparseInvariant cfg env ctx state actual := by
  have reserved := valid.bindings.reserved
  have same : staticCursor env state actual = shadow := by
    calc
      staticCursor env state actual =
          staticCursor env state { shadow with reserved := actual.reserved } :=
        congrArg (staticCursor env state) related.2
      _ = shadow := by simp only [staticCursor, reserved]
  exact ⟨by simpa only [reserved] using! related.1, same.symm ▸ valid⟩

theorem sparse_invariants (related : List.Forall₂ SparseReplay.Below actual shadow)
    (valid : ∀ c ∈ shadow, Invariant cfg env ctx state c) :
    ∀ c ∈ actual, SparseInvariant cfg env ctx state c := by
  induction related with
  | nil => simp
  | @cons a b actual shadow related relations ih =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact sparse_invariant (valid b (by simp)) related
      · exact ih (fun c hc ↦ valid c (by simp [hc])) c hc

/-- The source-directed compiler constructs a canonical sparse replay and its return invariant.
There are no incoming shadow witnesses or intermediate history/summary premises. -/
theorem sparse_correct (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state program = .ok result)
    (conditions : result.summary.Conditions cfg env decls)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx program)
      (DynamicPreparationMatch.spine (result.output.tree cfg env)) after ∧
      ∀ c ∈ after, SparseInvariant cfg env ctx result.after c := by
  let shadow := before.map (staticCursor env state)
  have shadowValid : ∀ c ∈ shadow, Invariant cfg env ctx state c := by
    intro c hc
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp hc
    exact (valid original member).exact
  let receipt := correct cfg env ctx decls gadgets fuel state program shadow result
    positive rounds accepted conditions shadowValid
  have related : List.Forall₂ SparseReplay.Below before shadow := by
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro c hc
    exact ⟨(valid c hc).bound, rfl⟩
  have occupied : shadow ≠ [] := by
    cases before with
    | nil => exact False.elim (nonempty rfl)
    | cons cursor rest => exact List.cons_ne_nil _ _
  have reserved : ∀ c ∈ shadow, c.reserved = env.eval state.bindings.next := by
    intro c hc
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp hc
    rfl
  obtain ⟨after, replay, relations⟩ := SparseReplay.refine_dense receipt.sourceProof.plan.derivation
    occupied (env.eval state.bindings.next) reserved related
  exact ⟨after, replay, sparse_invariants relations receipt.invariant⟩

theorem sparse_compilation (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv)
    (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state program = .ok result)
    (conditions : result.summary.Conditions cfg env decls)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    (SparseReplay.certifyAll cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx program)
      (result.output.tree cfg env)).isSome = true ∧
    GuardedTargetExecution.expand targetGadgets result.output.budget fuel
      (LocalLowering.targetContext cfg env) (result.output.program cfg).spine =
      .ok (result.output.tree cfg env) := by
  obtain ⟨after, replay, invariants⟩ := sparse_correct cfg env ctx decls gadgets fuel state program
    before result positive rounds accepted conditions nonempty valid
  exact ⟨replay.accepted nonempty, (result.output.decoding cfg env targetGadgets fuel).expands⟩

#verify_clean sparse_invariant
#verify_clean sparse_invariants
#verify_clean sparse_correct
#verify_clean sparse_compilation

end FormalRV.Compile.HierarchicalLowering
