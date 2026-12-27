import FormalRV.Compile.Lowering.Loops.CompiledLoopIterations

/-!
# Decoding of retained source and target loops

This module proves `correct`: the constructed iteration proof decodes the retained source and target loops
(`tree`, `decoding`). Bounds are read in the enclosing environment before the binder is installed
(`source_index`, `source_range`), and trip counts are arbitrary; no unrolled file, intermediate history or
target decoding receipt is a theorem input.
-/

namespace FormalRV.Compile.CompiledLoopSyntax

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (Gadget)
open FormalRV.Shor.Program.GateLang (GExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config State bases)
open HierarchicalLowering (SparseInvariant)
open LoopBinderContext (environment context)
open CompiledLoopIterations (entry)

def tree (cfg : Config) (env : Environment) (binder : String) (lo hi : IdxExpr)
    (output : RecursiveChoice.Output) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (env.eval hi - env.eval lo)).map
    (fun i ↦ output.tree cfg (environment env binder (env.eval lo) i)))) .skip

noncomputable def decoding (cfg : Config) (env : Environment) (binder : String)
    (lo hi : IdxExpr) (output : RecursiveChoice.Output) (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets (output.budget + 2) fuel
      (LocalLowering.targetContext cfg env)
      [.forRange binder lo hi (output.program cfg)] (tree cfg env binder lo hi output) := by
  apply TargetComposition.Derivation.range
    (fun i ↦ output.tree cfg (environment env binder (env.eval lo) i))
  · intro i hi
    exact TargetContinuation.budget
      (output.decoding cfg (environment env binder (env.eval lo) i) gadgets fuel) 1
  · exact .nil

theorem source_index (env : Environment) (source : GExpr) (target : IdxExpr)
    (accepted : SourceIndex.lower source = some target) :
    (CheckedExecution.sourceContext env).index source = env.eval target := by
  have h := SourceIndex.sound source target env.vars env.arrays accepted
  have scalars : (fun name ↦ ((env.vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0) =
      (fun name ↦ (env.vars.lookup name).getD 0) := funext (SourceScope.scalar_lookup _)
  simpa only [scalars] using! h

theorem source_range (cfg : Config) (env : Environment) (binder : String)
    (lo hi : GExpr) (targetLo targetHi : IdxExpr)
    (loweredLo : SourceIndex.lower lo = some targetLo)
    (loweredHi : SourceIndex.lower hi = some targetHi)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (decls : List (String × String × Nat))
    (source : QParamPPMAST) (output : RecursiveChoice.Output) (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval targetHi - env.eval targetLo,
      SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (context env binder (env.eval targetLo) i) source)
        (DynamicPreparationMatch.spine
          (output.tree cfg (environment env binder (env.eval targetLo) i))) (cursors (i + 1))) :
    SparseReplay.Derivation cfg.code decls (cursors 0)
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder lo hi source))
      (DynamicPreparationMatch.spine (tree cfg env binder targetLo targetHi output))
      (cursors (env.eval targetHi - env.eval targetLo)) := by
  have result := SparsePreparationLoop.range cfg.code decls cursors
    (fun i ↦ SourceExecution.expand gadgets fuel (context env binder (env.eval targetLo) i) source)
    (fun i ↦ DynamicPreparationMatch.spine
      (output.tree cfg (environment env binder (env.eval targetLo) i)))
    (env.eval targetHi - env.eval targetLo) 0 (fun i _ hi ↦ steps i (by omega))
  simp only [SourceComposition.expansion, SourceExecution.expandBody]
  rw [source_index env lo targetLo loweredLo, source_index env hi targetHi loweredHi]
  simpa only [SourceComposition.expansion,
    tree, DynamicPreparationMatch.spine, ParametricExpansion.spine_sequence,
    List.append_nil, List.range'_eq_map_range, List.map_map, Function.comp_def, Nat.zero_add,
    context, environment, EnvironmentTransport.bind, CheckedExecution.sourceContext] using! result

/-- Accepted body lowering constructs both the retained loop replay and its next-slot invariant. -/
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
      (context env binder (env.eval targetLo) 0) (entry gadgets source imports position) c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder lo hi source))
      (DynamicPreparationMatch.spine (tree cfg env binder targetLo targetHi result.output)) after ∧
      ∀ c ∈ after, SparseInvariant cfg
        (environment env binder (env.eval targetLo) (env.eval targetHi - env.eval targetLo))
        (context env binder (env.eval targetLo) (env.eval targetHi - env.eval targetLo))
        (entry gadgets source imports position) c := by
  obtain ⟨cursors, initial, invariants, steps⟩ := CompiledLoopIterations.histories cfg env binder
    (env.eval targetLo) (env.eval targetHi - env.eval targetLo) gadgets source imports position
    serial fuel decls result accepted unused baseFree positive rounds conditions fresh room
    before nonempty valid
  refine ⟨cursors (env.eval targetHi - env.eval targetLo), ?_, (invariants _ le_rfl).2⟩
  rw [← initial]
  exact source_range cfg env binder lo hi targetLo targetHi loweredLo loweredHi gadgets fuel
    decls source result.output cursors (fun i hi ↦ (steps i hi).1)

#verify_clean decoding
#verify_clean source_index
#verify_clean source_range
#verify_clean correct

end FormalRV.Compile.CompiledLoopSyntax
