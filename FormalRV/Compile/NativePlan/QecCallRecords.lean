import FormalRV.Compile.Lowering.Records.CallSubstitution
import FormalRV.Compile.NativePlan.NativePlanHeaders

/-!
# Authored-record window of a call

A call's declared authored-record window must be reserved before earlier scratch writes. This module
proves substitution, loop closure and allocation separation for that window (`endpoint_eval`,
`declared_record_bound`, `scratch_separated`, `joined_cursor`, `loop_window`,
`certified_gadget_window`) without expanding calls or choosing parameter witnesses. The callee-width
premise is the separate declaration and body obligation; a declaration alone does not establish it.
-/

namespace FormalRV.Compile.QecCallRecords
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment disjoint)

def base (bindings : List (String × IdxExpr)) : IdxExpr :=
  (bindings.lookup "rv_recbase").getD (.lit 0)

def endpoint (bindings : List (String × IdxExpr)) (width : IdxExpr) : IdxExpr :=
  ArtifactSurface.foldIndex (.add (base bindings) (CallSubstitution.index bindings width))

theorem endpoint_eval (bindings : List (String × IdxExpr)) (width : IdxExpr)
    (env : Environment) :
    env.eval (endpoint bindings width) =
      env.eval (base bindings) + (CallSubstitution.bind env bindings).eval width := by
  simp only [endpoint, Environment.eval, ArtifactSurface.foldIndex_correct, nexpr_eval]
  exact congrArg (fun n ↦ env.eval (base bindings) + n)
    (CallSubstitution.index_eval env bindings width)

theorem declared_record_bound (bindings : List (String × IdxExpr))
    (width hi : IdxExpr) (env : Environment)
    (declared : (CallSubstitution.bind env bindings).eval hi ≤
      (CallSubstitution.bind env bindings).eval width) :
    env.eval (base bindings) + (CallSubstitution.bind env bindings).eval hi ≤
      env.eval (endpoint bindings width) := by
  rw [endpoint_eval]
  exact Nat.add_le_add_left declared _

theorem scratch_separated (bindings : List (String × IdxExpr))
    (width lo hi : IdxExpr) (env : Environment) (cursor amount : Nat)
    (declared : (CallSubstitution.bind env bindings).eval hi ≤
      (CallSubstitution.bind env bindings).eval width)
    (reserved : env.eval (endpoint bindings width) ≤ cursor) :
    disjoint
      (env.eval (base bindings) + (CallSubstitution.bind env bindings).eval lo,
       env.eval (base bindings) + (CallSubstitution.bind env bindings).eval hi)
      (cursor, cursor + amount) :=
  Or.inl ((declared_record_bound bindings width hi env declared).trans reserved)

theorem joined_cursor (old : IdxExpr) (bindings : List (String × IdxExpr))
    (width : IdxExpr) (env : Environment) :
    env.eval old ≤ env.eval (NativePlanHeaders.capacity old (endpoint bindings width)) ∧
      env.eval (endpoint bindings width) ≤
        env.eval (NativePlanHeaders.capacity old (endpoint bindings width)) :=
  NativePlanHeaders.capacity_bounds _ _ env

theorem loop_window (accepted : SymbolicBoundWalk.boundOver v lo hi
    (endpoint bindings width) = some ceiling)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (i : Nat)
    (lower : lo.eval env arrays ≤ i) (upper : i < hi.eval env arrays) :
    (endpoint bindings width).eval (Core.Symbolic.Env.update env v i) arrays ≤
      ceiling.eval env arrays :=
  (SymbolicBoundWalk.sound v lo hi _ ceiling accepted).2 env arrays i lower upper

theorem certified_gadget_window
    (accepted : NativePlanHeaders.gadgetCheck source target name plan = true)
    (sourceFound : source.gadgets.find? (fun g ↦ g.name == name) = some sg)
    (targetFound : target.gadgets.find? (fun g ↦ g.gname == name) = some tg)
    (targetQ : target.progQ = some blocks)
    (bindings : List (String × IdxExpr)) (env : Environment) :
    env.eval (base bindings) +
      (CallSubstitution.bind env bindings).eval plan.step.after.resources.records ≤
        env.eval (endpoint bindings tg.gtotals.tBits) :=
  declared_record_bound bindings tg.gtotals.tBits plan.step.after.resources.records env
    (NativePlanHeaders.gadget_bound accepted sourceFound targetFound targetQ
      (CallSubstitution.bind env bindings)).2.2

#verify_clean endpoint_eval
#verify_clean declared_record_bound
#verify_clean scratch_separated
#verify_clean joined_cursor
#verify_clean loop_window
#verify_clean certified_gadget_window
end FormalRV.Compile.QecCallRecords
