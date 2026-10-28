import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveSyntax

/-!
# Decoding of complementary retained choice loops

This module gives reusable decoding and branch selection for two complementary retained choice loops:
`instructions` and `tree` give the syntax, `loop_decoding` and `decoding` its decoding, and `selected_spine`
selects the taken branch. Bodies are supplied uniformly in their actual target environments, so retained loops
inside an arm use the same decoding interface as ordinary statements.
-/

namespace FormalRV.Compile.RecordChoiceSyntax

open FormalRV.QParamQEC.Syntax (Prog)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedTargetExecution (Action)
open ChoiceSpine (yesName noName)
open ScopedRecursiveLowering (loopTree)

def instructions (serial : Nat) (guard : IdxExpr) (left right : List Prog) : List Prog :=
  [ScopedChoiceSyntax.loop left (yesName serial) guard,
    ScopedChoiceSyntax.loop right (noName serial) (.sub (.lit 1) guard)]

def tree (env : Environment) (serial : Nat) (guard : IdxExpr)
    (left right : Environment → Action) : Action :=
  TargetContinuation.attach (loopTree env (yesName serial) (env.eval guard) left)
    (loopTree env (noName serial) (1 - env.eval guard) right)

noncomputable def loop_decoding (env : Environment) (name : String) (bound : IdxExpr)
    (inside : ∀ env, TargetComposition.Derivation gadgets budget fuel
      (RelocatedSurgerySyntax.context env) bodyInstructions (body env)) :
    TargetComposition.Derivation gadgets (budget + 2) fuel (RelocatedSurgerySyntax.context env)
      (ScopedChoiceSyntax.loop bodyInstructions name bound).spine
      (loopTree env name (env.eval bound) body) := by
  apply TargetComposition.Derivation.range
    (fun i ↦ body (EnvironmentTransport.bind env name i))
  · intro i member
    have receipt := inside (EnvironmentTransport.bind env name i)
    rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized receipt]
    simpa only [RelocatedSurgerySyntax.context, EnvironmentTransport.bind, Environment.eval,
      nexpr_eval, Nat.zero_add] using TargetContinuation.budget receipt 1
  · exact .nil

noncomputable def decoding (env : Environment) (serial : Nat) (guard : IdxExpr)
    (left : ∀ env, TargetComposition.Derivation gadgets leftBudget fuel
      (RelocatedSurgerySyntax.context env) a (first env))
    (right : ∀ env, TargetComposition.Derivation gadgets rightBudget fuel
      (RelocatedSurgerySyntax.context env) b (second env)) :
    TargetComposition.Derivation gadgets ((leftBudget + 2) + (rightBudget + 2)) fuel
      (RelocatedSurgerySyntax.context env) (instructions serial guard a b)
      (tree env serial guard first second) :=
  TargetContinuation.append (loop_decoding env (yesName serial) guard left)
    (loop_decoding env (noName serial) (.sub (.lit 1) guard) right)

theorem selected_spine (env : Environment) (serial : Nat) (guard : IdxExpr)
    (left right : Environment → Action) (selected : Bool)
    (count : env.eval guard = if selected then 1 else 0) :
    DynamicPreparationMatch.spine (tree env serial guard left right) =
      DynamicPreparationMatch.spine
        ((if selected then left else right)
          (ChoiceSyntax.selectedEnvironment env (yesName serial) (noName serial) selected)) := by
  cases selected <;> simp [tree, count, loopTree, ChoiceSyntax.selectedEnvironment,
    TargetContinuation.spine_attach, DynamicPreparationMatch.spine, GuardedTargetExecution.sequence]

#verify_clean loop_decoding
#verify_clean decoding
#verify_clean selected_spine

end FormalRV.Compile.RecordChoiceSyntax
