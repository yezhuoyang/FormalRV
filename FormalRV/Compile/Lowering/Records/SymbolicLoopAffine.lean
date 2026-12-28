import FormalRV.Compile.Lowering.Records.CallSubstitution
import FormalRV.Compile.Index.IndexScope
import FormalRV.Compile.Lowering.Records.AffineLoopReturn

/-!
# Symbolic affine test for loop record exports

This module defines the symbolic affine test used for loop record exports: sampling at zero and one
(`sample`) only proposes a stride (`step`), and acceptance also checks a normalized identity
(`normal`) for the entire expression (`step_checked`, `step_sound`). `candidate`, `candidate_sound`
and `candidate_unique` recover an iteration from an index, and `injective` and `entry_index` give
the affine entries. Natural subtraction, arbitrary tables and nonzero loop lower bounds retain exact
semantics.
-/

namespace FormalRV.Compile.SymbolicLoopAffine

open FormalRV.Core
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

def normal (e : IdxExpr) : IdxExpr :=
  IndexNormalization.normalize (ArtifactSurface.foldIndex e)

theorem normal_eval (e : IdxExpr) (vars : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv) :
    (normal e).eval vars tables = e.eval vars tables := by
  rw [normal, IndexNormalization.normalize_correct, ArtifactSurface.foldIndex_correct]

def sample (binder : String) (value source : IdxExpr) : IdxExpr :=
  normal (CallSubstitution.raw [(binder, value)] source)

theorem sample_eval (binder : String) (value source : IdxExpr)
    (vars : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv) :
    (sample binder value source).eval vars tables =
      source.eval (Symbolic.Env.update vars binder (value.eval vars tables)) tables := by
  rw [sample, normal_eval]
  induction source with
  | var name =>
      by_cases same : binder = name
      · subst name
        simp [CallSubstitution.raw, List.lookup, nexpr_eval, Symbolic.Env.update]
      · simp [CallSubstitution.raw, List.lookup, nexpr_eval, Symbolic.Env.update,
          beq_eq_false_iff_ne.mpr (Ne.symm same), Ne.symm same]
  | _ => simp_all [CallSubstitution.raw, nexpr_eval]

theorem bind_shadow (vars : String → Nat) (binder : String) (first second : Nat) :
    Symbolic.Env.update (Symbolic.Env.update vars binder first) binder second =
      Symbolic.Env.update vars binder second := by
  funext name
  by_cases same : name = binder <;> simp [Symbolic.Env.update, same]

def step (binder : String) (source : IdxExpr) : Option Nat :=
  match ArtifactSurface.foldIndex
      (.sub (sample binder (.lit 1) source) (sample binder (.lit 0) source)) with
  | .lit stride =>
      if 0 < stride ∧ normal source =
          normal (.add (sample binder (.lit 0) source) (.mul (.lit stride) (.var binder))) then
        some stride
      else none
  | _ => none

theorem step_checked (accepted : step binder source = some stride) :
    0 < stride ∧ normal source =
      normal (.add (sample binder (.lit 0) source) (.mul (.lit stride) (.var binder))) := by
  unfold step at accepted
  split at accepted
  · split at accepted
    · cases Option.some.inj accepted
      assumption
    · cases accepted
  · cases accepted

theorem step_sound (accepted : step binder source = some stride)
    (vars : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv) (i : Nat) :
    source.eval (Symbolic.Env.update vars binder i) tables =
      source.eval (Symbolic.Env.update vars binder 0) tables + stride * i := by
  have identity := congrArg (fun e : IdxExpr ↦
    e.eval (Symbolic.Env.update vars binder i) tables) (step_checked accepted).2
  simpa only [normal_eval, nexpr_eval, sample_eval, bind_shadow, Symbolic.Env.update, ite_true]
    using identity

theorem injective (accepted : step binder source = some stride)
    (vars : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv) (i j : Nat)
    (same : source.eval (Symbolic.Env.update vars binder i) tables =
      source.eval (Symbolic.Env.update vars binder j) tables) : i = j := by
  rw [step_sound accepted vars tables i, step_sound accepted vars tables j] at same
  exact Nat.eq_of_mul_eq_mul_left (step_checked accepted).1 (Nat.add_left_cancel same)

def entry (reg : FormalRV.QParamPPM.CReg) (binder : String) (source : IdxExpr)
    (stride lower : Nat) (vars : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv) :
    AffineLoopSummary.Entry :=
  ⟨reg, source.eval (Symbolic.Env.update vars binder lower) tables, stride⟩

theorem entry_index (accepted : step binder source = some stride)
    (reg : FormalRV.QParamPPM.CReg) (vars : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv)
    (lower i : Nat) :
    (entry reg binder source stride lower vars tables).index i =
      source.eval (Symbolic.Env.update vars binder (lower + i)) tables := by
  dsimp only [entry, AffineLoopSummary.Entry.index]
  rw [step_sound accepted vars tables lower, step_sound accepted vars tables (lower + i)]
  rw [Nat.mul_add, Nat.add_assoc]

def candidate (binder : String) (source requested chosen : IdxExpr) : Bool :=
  sample binder chosen source == normal requested

theorem candidate_sound (accepted : candidate binder source requested chosen = true)
    (vars : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv) :
    source.eval (Symbolic.Env.update vars binder (chosen.eval vars tables)) tables =
      requested.eval vars tables := by
  have identity := congrArg (fun e : IdxExpr ↦ e.eval vars tables) (beq_iff_eq.mp accepted)
  simpa only [sample_eval, normal_eval] using identity

theorem candidate_unique (affine : step binder source = some stride)
    (matched : candidate binder source requested chosen = true)
    (vars : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv) (i : Nat)
    (written : source.eval (Symbolic.Env.update vars binder i) tables =
    requested.eval vars tables) : i = chosen.eval vars tables :=
  injective affine vars tables i _ (written.trans (candidate_sound matched vars tables).symm)

#verify_clean candidate_sound
#verify_clean candidate_unique
#verify_clean normal_eval
#verify_clean sample_eval
#verify_clean bind_shadow
#verify_clean step_checked
#verify_clean step_sound
#verify_clean injective
#verify_clean entry_index

end FormalRV.Compile.SymbolicLoopAffine
