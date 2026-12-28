import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveFraming
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopLowering

/-!
# Framed body of a checked loop lowering

This module shows that the checked second lowering of a loop supplies its framed body without an
assumed iteration correspondence: `construct` builds the framing, and `relative` and `relocated`
show that the relative retained syntax relocates to the compiler's exact output.
-/

namespace FormalRV.Compile.ScopedLoopFraming

open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open ScopedLoopLowering (Result)

def relative (r : Result cfg offset above depth serial caller gadgets binder lo hi source) : Prog :=
  .forRange binder lo hi (ScopedControlLowering.pack r.body.instructions)

theorem relocated (r : Result cfg offset above depth serial caller gadgets binder lo hi source) :
    ProgramRelocation.program offset above (relative r) = r.program := by
  simp only [relative, ProgramRelocation.program, ScopedControlLowering.pack_move,
    ScopedLoopLowering.Result.program, ScopedLoopSyntax.program]

noncomputable def construct
    (r : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (checked : ScopedRecursiveFraming.check offset above r.lowered = true)
    (names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ "LogicalAncilla")
    (env : Environment) (targets : List Gadget) (fuel : Nat)
    (decls : List (String × String × Nat)) :
    CallRangeFraming.Certificate cfg.code decls targets (r.lowered.budget + 2) fuel env offset
      [relative r] (r.tree env) :=
  CallRangeFraming.construct cfg.code decls targets r.lowered.budget fuel env offset
    r.body.instructions (r.lowered.tree offset above) binder lo hi r.budget.offsetFree
    (fun e ↦ ScopedRecursiveFraming.construct r.lowered offset checked names e targets fuel decls)

#verify_clean relocated
#verify_clean construct

end FormalRV.Compile.ScopedLoopFraming
