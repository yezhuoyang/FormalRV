import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopIterations
import FormalRV.Compile.Lowering.Loops.CompiledLoopSyntax

/-!
# Retained loop syntax from a scoped body receipt

This module shows that the same scoped body receipt determines retained loop syntax and its decoded action
tree (`program`, `tree`, `decoding`). Bounds are evaluated before the iteration variable is bound, and
`source_range` and `source_range_context` compose the generated iteration histories into source replay without
unrolling the emitted program.
-/

namespace FormalRV.Compile.ScopedLoopSyntax

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog Gadget)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedLoopIterations (environment context)

def tree (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (binder : String) (lo hi : IdxExpr) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (env.eval hi - env.eval lo)).map
    (fun i ↦ d.tree offset above (environment env binder (env.eval lo) i)))) .skip

def program (instructions : List Prog) (offset : ProgramRelocation.Offsets) (above : Nat)
    (binder : String) (lo hi : IdxExpr) : Prog :=
  .forRange binder lo hi
    (ScopedControlLowering.pack (instructions.map (ProgramRelocation.program offset above)))

noncomputable def decoding
    (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (binder : String) (lo hi : IdxExpr) (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets (d.budget + 2) fuel
      (RelocatedSurgerySyntax.context env)
      [program output.instructions offset above binder lo hi]
      (tree d env offset above binder lo hi) := by
  apply TargetComposition.Derivation.range
    (fun i ↦ d.tree offset above (environment env binder (env.eval lo) i))
  · intro i inside
    have receipt := d.decoding offset above (environment env binder (env.eval lo) i) gadgets fuel
    rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized receipt]
    exact TargetContinuation.budget receipt 1
  · exact .nil

theorem source_range_context (d : ScopedRecursiveLowering.Lowered cfg depth serial before source
    output)
    (env : Environment) (ctx : Instrument.Context)
    (scalars : LoopSourceContext.Scalars env ctx) (arrays : ctx.aenv = env.arrays)
    (offset : ProgramRelocation.Offsets) (above : Nat) (binder : String)
    (lo hi : GExpr) (targetLo targetHi : IdxExpr)
    (loweredLo : SourceIndex.lower lo = some targetLo)
    (loweredHi : SourceIndex.lower hi = some targetHi)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (decls : List (String × String × Nat))
    (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval targetHi - env.eval targetLo,
      SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (LoopSourceContext.iteration ctx binder (env.eval
          targetLo) i) source)
        (DynamicPreparationMatch.spine
          (d.tree offset above (environment env binder (env.eval targetLo) i))) (cursors (i + 1))) :
    SparseReplay.Derivation cfg.code decls (cursors 0)
      (SourceExecution.expand gadgets fuel ctx
        (.forRange binder lo hi source))
      (DynamicPreparationMatch.spine (tree d env offset above binder targetLo targetHi))
      (cursors (env.eval targetHi - env.eval targetLo)) := by
  have result := SparsePreparationLoop.range cfg.code decls cursors
    (fun i ↦ SourceExecution.expand gadgets fuel (LoopSourceContext.iteration ctx binder (env.eval
      targetLo) i) source)
    (fun i ↦ DynamicPreparationMatch.spine
      (d.tree offset above (environment env binder (env.eval targetLo) i)))
    (env.eval targetHi - env.eval targetLo) 0 (fun i _ hi ↦ steps i (by omega))
  simp only [SourceComposition.expansion, SourceExecution.expandBody]
  have lower : ctx.index lo = env.eval targetLo :=
    LoopSourceContext.index scalars arrays loweredLo
  have upper : ctx.index hi = env.eval targetHi :=
    LoopSourceContext.index scalars arrays loweredHi
  rw [lower, upper]
  simpa only [SourceComposition.expansion, tree, DynamicPreparationMatch.spine,
    ParametricExpansion.spine_sequence, List.append_nil, List.range'_eq_map_range, List.map_map,
    Function.comp_def, Nat.zero_add, LoopSourceContext.iteration, LoopSourceContext.bind] using
      result

theorem source_range (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat) (binder : String)
    (lo hi : GExpr) (targetLo targetHi : IdxExpr)
    (loweredLo : SourceIndex.lower lo = some targetLo)
    (loweredHi : SourceIndex.lower hi = some targetHi)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (decls : List (String × String × Nat))
    (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval targetHi - env.eval targetLo,
      SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (context env binder (env.eval targetLo) i) source)
        (DynamicPreparationMatch.spine
          (d.tree offset above (environment env binder (env.eval targetLo) i))) (cursors (i + 1))) :
    SparseReplay.Derivation cfg.code decls (cursors 0)
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder lo hi source))
      (DynamicPreparationMatch.spine (tree d env offset above binder targetLo targetHi))
      (cursors (env.eval targetHi - env.eval targetLo)) := by
  exact source_range_context d env (CheckedExecution.sourceContext env)
    (funext (SourceScope.scalar_lookup _)) rfl offset above binder lo hi targetLo targetHi
    loweredLo loweredHi gadgets fuel decls cursors steps

#verify_clean decoding
#verify_clean source_range_context
#verify_clean source_range

end FormalRV.Compile.ScopedLoopSyntax
