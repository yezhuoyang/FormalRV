import FormalRV.Compile.Lowering.Loops.CompiledLoopSyntax
import FormalRV.Compile.Lowering.Loops.LoopRecordHistory

/-!
# Returned record family of a compiled loop

This module recovers a path to each final branch (`path`) and constructs the loop's returned record `family`
from the body compiled at its symbolic iteration positions; `row`, `ledger`, `returned` and `correct` relate
the family to the iteration histories. The record bands are absolute: zero extra translation does not mean
zero reserved capacity, and allocation remains governed by the four bounds of
`CompiledLoopIterations.histories`.
-/

namespace FormalRV.Compile.CompiledLoopRecords

open TranslationValidation (Environment)
open LocalLowering (Config State bases)
open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr)
open HierarchicalLowering (SparseInvariant)
open LoopBinderContext (environment context)
open CompiledLoopIterations (entry)
open GuardedPreparationCursor (Cursor)
open ContextHistory (History Relates Branches)
open FormalRV.QEC.Parametric (IdxExpr)

/-- Every final cursor has a concrete predecessor path with the compiler's exact histories. -/
theorem path (envs : Nat → Environment) (before after : State) (cursors : Nat → List Cursor)
    (count : Nat)
    (steps : ∀ i < count, Branches (envs i) before after (cursors i) (cursors (i + 1)))
    (output : Cursor) (member : output ∈ cursors count) :
    ∃ nodes : Nat → Cursor, ∃ histories : Nat → History,
      nodes 0 ∈ cursors 0 ∧ nodes count = output ∧
      ∀ i < count, Relates (envs i) before after (nodes i) (nodes (i + 1)) (histories i) := by
  induction count generalizing output with
  | zero => exact ⟨fun _ ↦ output, fun _ ↦ {}, member, rfl, by intros; omega⟩
  | succ count ih =>
      obtain ⟨previous, present, history, related⟩ := steps count (by omega) output member
      obtain ⟨nodes, histories, initial, last, earlier⟩ :=
        ih (fun i hi ↦ steps i (by omega)) previous present
      refine ⟨Function.update nodes (count + 1) output,
        Function.update histories count history, ?_, by simp, ?_⟩
      · simpa using! initial
      · intro i hi
        by_cases finalStep : i = count
        · subst i
          simpa [last] using! related
        · have hn : i ≠ count + 1 := by omega
          have hs : i + 1 ≠ count + 1 := by omega
          simpa only [Function.update_of_ne finalStep, Function.update_of_ne hn,
            Function.update_of_ne hs] using! earlier i (by omega)

/-- Bands in this descriptor already contain the iteration's absolute allocation offset. -/
def family (binder : String) (lo hi : IdxExpr) (before after : State) : RecordFamilies.Family :=
  ⟨binder, lo, hi, .lit 0, .lit 0, ChoiceContext.records before after⟩

theorem row (env : Environment) (binder : String) (lo hi : IdxExpr)
    (before after : State) (i : Nat) (history : History) :
    LoopRecordHistory.row env (family binder lo hi before after) i history =
      SymbolicRecordLookup.history
        (LoopBinderContext.environment env binder (env.eval lo) i) history.records := by
  have shifted : RecordLedger.shifted 0 = id := by
    funext write
    simp [RecordLedger.shifted]
  simp only [LoopRecordHistory.row, LoopRecordHistory.slot, family, Environment.eval,
    nexpr_eval, Nat.mul_zero, Nat.add_zero, shifted, List.map_id]
  rfl

/-- The real output ledger is exactly the sequential family execution, including its used log. -/
theorem ledger (env : Environment) (binder : String) (lo hi : IdxExpr)
    (before after : State) (nodes : Nat → Cursor) (histories : Nat → History) (count : Nat)
    (steps : ∀ i < count, Relates
      (LoopBinderContext.environment env binder (env.eval lo) i)
      before after (nodes i) (nodes (i + 1)) (histories i)) :
    (nodes count).records = LoopRecordHistory.execute env (family binder lo hi before after)
      histories count (nodes 0).records := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [(steps count (by omega)).ledger, LoopRecordHistory.execute, row,
        ih (fun i hi ↦ steps i (by omega))]

/-- Returned record tracking is constructed for every output branch, including an empty loop. -/
theorem returned (env : Environment) (binder : String) (lo hi : IdxExpr)
    (before after : State) (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval hi - env.eval lo, Branches
      (LoopBinderContext.environment env binder (env.eval lo) i)
      before after (cursors i) (cursors (i + 1)))
    (imports : List RecordFamilies.Export)
    (initial : ∀ c ∈ cursors 0, RecordFamilies.Tracks env imports c.records) :
    ∀ output ∈ cursors (env.eval hi - env.eval lo),
      RecordFamilies.Tracks env (.loop (family binder lo hi before after) :: imports)
        output.records := by
  intro output member
  obtain ⟨nodes, histories, input, last, runs⟩ := path
    (LoopBinderContext.environment env binder (env.eval lo)) before after cursors
    (env.eval hi - env.eval lo) steps output member
  have tracked := LoopRecordHistory.sequential_tracked env (family binder lo hi before after)
    histories (fun i hi ↦ ChoiceContext.records_prefix (runs i hi).records)
    (fun i hi ↦ (runs i hi).valid.records) (initial (nodes 0) input)
  change RecordFamilies.Tracks env (.loop (family binder lo hi before after) :: imports)
    (LoopRecordHistory.execute env (family binder lo hi before after) histories
      (env.eval hi - env.eval lo) (nodes 0).records) at tracked
  rw [← ledger env binder lo hi before after nodes histories _ runs, last] at tracked
  exact tracked

/-- Accepted body compilation supplies the replay, next-slot invariant and returned family. -/
theorem correct (cfg : Config) (env : Environment) (binder : String)
    (lo hi : GExpr) (targetLo targetHi : IdxExpr)
    (loweredLo : SourceIndex.lower lo = some targetLo)
    (loweredHi : SourceIndex.lower hi = some targetHi)
    (gadgets : PPMGadgetEnv) (source : QParamPPMAST) (imports position : State)
    (serial fuel : Nat) (decls : List (String × String × Nat)) (result : RecursiveChoice.Result)
    (accepted : RecursiveChoice.lower cfg (entry gadgets source imports position) serial source =
      .ok result)
    (unused : LoopBinderContext.free binder (entry gadgets source imports position).bindings = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < env.eval targetHi - env.eval targetLo,
      result.output.Conditions cfg (environment env binder (env.eval targetLo) i) decls)
    (fresh : ∀ i < env.eval targetHi - env.eval targetLo,
      ChoiceSpine.Fresh (environment env binder (env.eval targetLo) i))
    (room : ∀ i < env.eval targetHi - env.eval targetLo, ReservationTraversal.Ordered
      (bases (environment env binder (env.eval targetLo) i) result.after)
      (bases (environment env binder (env.eval targetLo) (i + 1))
        (entry gadgets source imports position)))
    (before : List Cursor) (nonempty : before ≠ [])
    (valid : ∀ c ∈ before, SparseInvariant cfg (environment env binder (env.eval targetLo) 0)
      (context env binder (env.eval targetLo) 0) (entry gadgets source imports position) c)
    (exports : List RecordFamilies.Export)
    (tracked : ∀ c ∈ before, RecordFamilies.Tracks env exports c.records) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder lo hi source))
      (DynamicPreparationMatch.spine
        (CompiledLoopSyntax.tree cfg env binder targetLo targetHi result.output)) after ∧
      (∀ c ∈ after, SparseInvariant cfg
        (environment env binder (env.eval targetLo) (env.eval targetHi - env.eval targetLo))
        (context env binder (env.eval targetLo) (env.eval targetHi - env.eval targetLo))
        (entry gadgets source imports position) c) ∧
      ∀ c ∈ after, RecordFamilies.Tracks env
        (.loop (family binder targetLo targetHi (entry gadgets source imports position)
          result.after) :: exports) c.records := by
  obtain ⟨cursors, initial, invariants, steps⟩ := CompiledLoopIterations.histories cfg env binder
    (env.eval targetLo) (env.eval targetHi - env.eval targetLo) gadgets source imports position
    serial fuel decls result accepted unused baseFree positive rounds conditions fresh room
    before nonempty valid
  refine ⟨cursors (env.eval targetHi - env.eval targetLo), ?_, (invariants _ le_rfl).2, ?_⟩
  · rw [← initial]
    exact CompiledLoopSyntax.source_range cfg env binder lo hi targetLo targetHi
      loweredLo loweredHi gadgets fuel decls source result.output cursors
      (fun i hi ↦ (steps i hi).1)
  · exact returned env binder targetLo targetHi (entry gadgets source imports position)
      result.after cursors (fun i hi ↦ (steps i hi).2) exports
      (by simpa only [initial] using! tracked)

#verify_clean path
#verify_clean row
#verify_clean ledger
#verify_clean returned
#verify_clean correct

end FormalRV.Compile.CompiledLoopRecords