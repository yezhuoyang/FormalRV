import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerCertificate
import FormalRV.Compile.Lowering.Walk.Source.SourceCounterExpansion

/-!
# Decoding of the descending counter-loop structure

This module decodes the retained ascending counter and singleton source-binder structure used for a descending
loop: `program`, `innerTree`, `tree` and `decoding` give the syntax and its decoding, with the source index
`lowerIndex` and the iteration environment `iteration` (`lower_value`, `iteration_value`, `spine_inner`,
`spine_tree`). Body instructions are supplied by a compiler receipt. The decoded tree keeps the administrative
counter in each target environment and is never identified with a tree whose environments omit that counter.
-/

namespace FormalRV.Compile.DescendingCounterSyntax

open FormalRV.QParamQEC.Syntax (Prog Gadget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecordCompilerCertificate (Receipt)
open EnvironmentTransport (bind)

def lowerIndex (counter : String) (hi : IdxExpr) : IdxExpr :=
  .sub (.sub hi (.lit 1)) (.var counter)

def program (instructions : List Prog) (counter binder : String) (hi : IdxExpr) : Prog :=
  .forRange counter (.lit 0) hi
    (.forRange binder (lowerIndex counter hi) (.add (lowerIndex counter hi) (.lit 1))
      (ScopedControlLowering.pack instructions))

def iteration (env : Environment) (counter binder : String) (hi : IdxExpr) (i : Nat) :=
  let outer := bind env counter i
  bind outer binder (outer.eval (lowerIndex counter hi))

def innerTree (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (counter binder : String) (hi : IdxExpr) (i : Nat) :
    GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence [d.tree (iteration env counter binder hi i)]) .skip

def tree (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (counter binder : String) (hi : IdxExpr) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (env.eval hi)).map
    (innerTree d env counter binder hi))) .skip

noncomputable def decoding
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (counter binder : String) (hi : IdxExpr)
    (targetGadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation targetGadgets (d.budget + 3) fuel
      (CheckedExecution.targetContext env) [program output.instructions counter binder hi]
      (tree d env counter binder hi) := by
  apply TargetComposition.Derivation.range (innerTree d env counter binder hi)
  · intro i inside
    let outer := bind env counter i
    have count : outer.eval (.add (lowerIndex counter hi) (.lit 1)) -
        outer.eval (lowerIndex counter hi) = 1 := by
      simp [Environment.eval, nexpr_eval]
    simp only [CheckedExecution.targetContext, Environment.eval, nexpr_eval, Nat.zero_add,
      Prog.spine] at ⊢
    change TargetComposition.Derivation targetGadgets (d.budget + 2) fuel
      (CheckedExecution.targetContext outer)
      [.forRange binder (lowerIndex counter hi) (.add (lowerIndex counter hi) (.lit 1))
        (ScopedControlLowering.pack output.instructions)] _
    unfold innerTree
    have singleton : [d.tree (iteration env counter binder hi i)] =
        (List.range (outer.eval (.add (lowerIndex counter hi) (.lit 1)) -
          outer.eval (lowerIndex counter hi))).map
            (fun _ ↦ d.tree (iteration env counter binder hi i)) := by simp [count]
    rw [singleton]
    apply TargetComposition.Derivation.range (fun _ ↦ d.tree (iteration env counter binder hi i))
    · intro j hj
      change j < outer.eval (.add (lowerIndex counter hi) (.lit 1)) -
        outer.eval (lowerIndex counter hi) at hj
      have zero : j = 0 := by omega
      subst j
      have receipt := d.decoding (iteration env counter binder hi i) targetGadgets fuel
      rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized receipt]
      simpa [iteration, outer, EnvironmentTransport.bind, CheckedExecution.targetContext] using!
        TargetContinuation.budget receipt 1
    · exact .nil
  · exact .nil

theorem lower_value (env : Environment) (counter : String) (hi : IdxExpr)
    (free : IndexScope.absent counter hi = true) (i : Nat) :
    (bind env counter i).eval (lowerIndex counter hi) = env.eval hi - 1 - i := by
  change (bind env counter i).eval hi - 1 - (bind env counter i).eval (.var counter) = _
  rw [LoopBinderContext.eval_free env counter i hi free]
  simp [Environment.eval, nexpr_eval, EnvironmentTransport.bind]

theorem iteration_value (env : Environment) (counter binder : String) (hi : IdxExpr)
    (free : IndexScope.absent counter hi = true) (i : Nat) :
    iteration env counter binder hi i = bind (bind env counter i) binder (env.eval hi - 1 - i) := by
  simp only [iteration, lower_value env counter hi free i]

theorem spine_inner
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (counter binder : String) (hi : IdxExpr) (i : Nat) :
    DynamicPreparationMatch.spine (innerTree d env counter binder hi i) =
      DynamicPreparationMatch.spine (d.tree (iteration env counter binder hi i)) := by
  simp [innerTree, GuardedTargetExecution.sequence, DynamicPreparationMatch.spine]

theorem spine_tree
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (counter binder : String) (hi : IdxExpr) :
    DynamicPreparationMatch.spine (tree d env counter binder hi) =
      (List.range (env.eval hi)).flatMap (fun i ↦
        DynamicPreparationMatch.spine (d.tree (iteration env counter binder hi i))) := by
  simp [tree, DynamicPreparationMatch.spine, ParametricExpansion.spine_sequence,
    List.flatMap_def, spine_inner, Function.comp_def]

#verify_clean lower_value
#verify_clean iteration_value
#verify_clean spine_inner
#verify_clean spine_tree
#verify_clean decoding

end FormalRV.Compile.DescendingCounterSyntax
