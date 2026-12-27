import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopFraming
import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramLowering

/-!
# Framed decoding of scoped program lowering

This module extracts relative syntax from actual scoped program construction (`relative`, `check`) and proves
that its framed decoding matches the compiler's symbolically relocated output, including retained ranges
(`relocated`). `construct` builds the framing evidence from the lowering derivation and `accepted` states the
result for an accepted lowering.
-/

namespace FormalRV.Compile.ScopedProgramFraming

open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open ScopedProgramLowering (Lowered)
open DynamicPreparationMatch (spine)

def relative (d : Lowered cfg scope offset above depth gadgets decls serial before source output) :
    List Prog :=
  match d with
  | @Lowered.block _ _ _ _ _ _ _ _ _ _ bodyOutput body _ => bodyOutput.instructions
  | .range result _ _ _ _ _ => [ScopedLoopFraming.relative result]
  | .seq a b => relative a ++ relative b

def check (d : Lowered cfg scope offset above depth gadgets decls serial before source output) :
    Bool :=
  match d with
  | .block body _ => ScopedRecursiveFraming.check offset above body
  | .range result _ _ _ _ _ => ScopedRecursiveFraming.check offset above result.lowered
  | .seq a b => check a && check b

theorem relocated
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output) :
    (relative d).map (ProgramRelocation.program offset above) = output.instructions := by
  induction d with
  | block => rfl
  | range result => exact congrArg (fun p ↦ [p]) (ScopedLoopFraming.relocated result)
  | seq a b ia ib => exact List.map_append.trans (congrArg₂ (· ++ ·) ia ib)

noncomputable def construct
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (checked : check d = true)
    (names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ "LogicalAncilla")
    (env : Environment) (targets : List Gadget) (fuel : Nat) :
    CallRangeFraming.Certificate cfg.code decls targets d.budget fuel env offset
      (relative d) (d.tree env) := by
  induction d with
  | block body admitted =>
      exact ScopedRecursiveFraming.construct body offset checked names env targets fuel decls
  | range result accepted indexedLo indexedHi admitted hygiene =>
      exact ScopedLoopFraming.construct result checked names env targets fuel decls
  | seq a b ia ib =>
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp checked
      let ca := ia left
      let cb := ib right
      refine ⟨TargetContinuation.attach ca.tree cb.tree,
        TargetContinuation.append ca.decoding cb.decoding, ?_⟩
      simpa only [Lowered.tree, TargetContinuation.spine_attach] using!
        List.rel_append ca.compatible cb.compatible

theorem accepted
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (checked : check d = true)
    (names : ∀ serial : Nat, cfg.dataFamily ++ "Merged" ++ toString serial ≠ "LogicalAncilla")
    (env : Environment) (targets : List Gadget) (fuel : Nat) :
    (TargetDerivationProducer.certify targets d.budget fuel
      (CallAtomicCorrespondence.context env offset) (relative d)).isSome = true :=
  TargetDerivationComplete.accepted (construct d checked names env targets fuel).decoding

#verify_clean relocated
#verify_clean construct
#verify_clean accepted

end FormalRV.Compile.ScopedProgramFraming
