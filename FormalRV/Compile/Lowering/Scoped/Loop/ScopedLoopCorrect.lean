import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopReturn

/-!
# Correctness of positioned scoped loop lowering

This module proves `correct`: accepted positioned body lowering constructs both the semantic return and the
scoped allocation context. Returned histories, origin separation and successful replay are conclusions, while
the body acceptance and its local semantic and iteration-room conditions remain explicit.
-/

namespace FormalRV.Compile.ScopedLoopCorrect

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config State bases)
open LoopBinderContext (environment context)
open CompiledLoopIterations (entry)
open HierarchicalLowering (SparseInvariant)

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
    (caller : ScopedAllocationContext.State) (above depth : Nat)
    (allocated : ScopedAllocationContext.Allocated env above depth caller)
    (callerPorts : ScopedPortRelocation.erase caller.ports = imports.bindings.ports)
    (tracked : ∀ c ∈ before, RecordFamilies.Tracks env caller.records c.records)
    (ports : ∀ c ∈ before, SymbolicPorts.Tracks env c.family imports.bindings.ports
      c.addressing.ancilla)
    (pitch : IdxExpr)
    (positioned : ArtifactSurface.foldIndex
      (entry gadgets source imports position).bindings.next =
        ArtifactSurface.foldIndex (LoopBodySlots.index binder targetLo caller.next pitch))
    (loFree : IndexScope.absent binder targetLo = true)
    (callerFree : IndexScope.absent binder caller.next = true)
    (pitchFree : IndexScope.absent binder pitch = true) :
    let returned := CompiledLoopContext.close binder targetLo targetHi
      (entry gadgets source imports position) result.after imports.bindings.ports caller.records
    let scopedState := ScopedLoopReturn.close caller depth binder targetLo targetHi
      (entry gadgets source imports position) result.after
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder lo hi source))
      (DynamicPreparationMatch.spine
        (CompiledLoopSyntax.tree cfg env binder targetLo targetHi result.output)) after ∧
      ScopedAllocationContext.Allocated env above depth scopedState ∧
      ∀ c ∈ after,
        FamilySparseContext.Invariant cfg env (CheckedExecution.sourceContext env) returned c ∧
        ScopedAllocationContext.Invariant env (CheckedExecution.sourceContext env) cfg.base
          above depth scopedState (FamilySparseContext.staticCursor env returned c) := by
  obtain ⟨after, replay, semantic⟩ := CompiledLoopContext.correct cfg env binder lo hi targetLo
    targetHi loweredLo loweredHi gadgets source imports position serial fuel decls result
    accepted unused baseFree positive rounds conditions fresh room before nonempty valid
    caller.records tracked ports
  have allocation := ScopedLoopReturn.allocated_folded allocated binder targetLo targetHi
    pitch (entry gadgets source imports position) result.after positioned loFree callerFree
    pitchFree
  refine ⟨after, replay, allocation, ?_⟩
  intro c member
  refine ⟨semantic c member, ?_⟩
  have joined := ScopedLoopReturn.context cfg env (CheckedExecution.sourceContext env)
    caller above depth binder targetLo targetHi (entry gadgets source imports position)
    result.after c allocation (by simpa only [callerPorts] using! semantic c member)
  simpa only [callerPorts] using! joined

#verify_clean correct

end FormalRV.Compile.ScopedLoopCorrect
