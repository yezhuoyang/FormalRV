import FormalRV.Compile.Lowering.Loops.LoopPortReturn
import FormalRV.Compile.Lowering.Loops.LoopExitPosition

/-!
# Exit state of a compiled loop

This module proves `correct`: constructed loop replay combines with its enclosing allocation state, the exact
returned record family and production-style uncertainty barriers for escaping prepared ports. The caller does
not supply iteration histories, return positions or post-loop lookup laws.
-/

namespace FormalRV.Compile.CompiledLoopExit

open TranslationValidation (Environment)
open LocalLowering (Config State bases)
open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr)
open HierarchicalLowering (SparseInvariant)
open LoopBinderContext (environment context)
open CompiledLoopIterations (entry)
open CompiledLoopRecords (family returned)
open GuardedPreparationCursor (Cursor)
open FormalRV.QEC.Parametric (IdxExpr)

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
    (tracked : ∀ c ∈ before, RecordFamilies.Tracks env exports c.records)
    (ports : ∀ c ∈ before, SymbolicPorts.Tracks env c.family imports.bindings.ports
      c.addressing.ancilla) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder lo hi source))
      (DynamicPreparationMatch.spine
        (CompiledLoopSyntax.tree cfg env binder targetLo targetHi result.output)) after ∧
      (∀ c ∈ after, SparseInvariant cfg env (CheckedExecution.sourceContext env)
        (LoopExitPosition.close binder targetLo targetHi
          (entry gadgets source imports position)) c) ∧
      (∀ c ∈ after, RecordFamilies.Tracks env
        (.loop (family binder targetLo targetHi (entry gadgets source imports position)
          result.after) :: exports) c.records) ∧
      ∀ index patch, SymbolicPorts.resolve index
        (LoopPortReturn.summary targetLo targetHi (entry gadgets source imports position)
          result.after imports.bindings.ports) = .ok patch →
        ∀ c ∈ after, c.addressing.ancilla (env.eval index) =
          some (c.family, env.eval patch, 0) := by
  obtain ⟨cursors, initial, invariants, steps⟩ := CompiledLoopIterations.histories cfg env binder
    (env.eval targetLo) (env.eval targetHi - env.eval targetLo) gadgets source imports position
    serial fuel decls result accepted unused baseFree positive rounds conditions fresh room
    before nonempty valid
  refine ⟨cursors (env.eval targetHi - env.eval targetLo), ?_, ?_, ?_, ?_⟩
  · rw [← initial]
    exact CompiledLoopSyntax.source_range cfg env binder lo hi targetLo targetHi
      loweredLo loweredHi gadgets fuel decls source result.output cursors
      (fun i hi ↦ (steps i hi).1)
  · intro c member
    exact LoopExitPosition.invariant cfg env binder targetLo targetHi _ c unused baseFree
      ((invariants _ le_rfl).2 c member)
  · exact returned env binder targetLo targetHi (entry gadgets source imports position)
      result.after cursors (fun i hi ↦ (steps i hi).2) exports
      (by simpa only [initial] using! tracked)

  · intro index patch acceptedLookup
    exact LoopPortReturn.lookup_summary (environment env binder (env.eval targetLo)) env
      targetLo targetHi (entry gadgets source imports position) result.after cursors
      (fun i hi ↦ (steps i hi).2) imports.bindings.ports
      (by simpa only [initial] using! ports) index patch acceptedLookup

#verify_clean correct

end FormalRV.Compile.CompiledLoopExit
