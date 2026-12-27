import FormalRV.Compile.Lowering.Scoped.ScopedConditionPlan

/-!
# Uniform checks for an extracted condition plan

This module checks an extracted condition plan uniformly (`check`, `admit`, with `check_sound` and `sound`).
Equal axes, distinct families and proved index separation establish commutation (`separated`, `commutes`),
certified index comparison establishes rotation-band ordering (`target`, `sameBound`, `normalized_eq`), and
required lexical ranges must match ranges already held by the caller (`scope`). `recursive_conditions`
discharges the conditions of a recursive lowering receipt.
-/

namespace FormalRV.Compile.ScopedConditionAdmission

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (LFactor LTarget)
open TranslationValidation (Environment)
open ScopedConditionPlan (Requirement Holds)
open SymbolicSelectorRange (Bound)

def separated (a b : IdxExpr) : Bool :=
  SymbolicSelectorRange.leq (.add a (.lit 1)) b ||
    SymbolicSelectorRange.leq (.add b (.lit 1)) a

theorem separated_sound (checked : separated a b = true) (env : Environment) :
    env.eval a ≠ env.eval b := by
  rcases Bool.or_eq_true_iff.mp checked with first | second
  · have bound := SymbolicSelectorRange.leq_sound first env
    change env.eval a + 1 ≤ env.eval b at bound
    omega
  · have bound := SymbolicSelectorRange.leq_sound second env
    change env.eval b + 1 ≤ env.eval a at bound
    omega

def commutes (a b : LFactor) : Bool :=
  decide (a.lkind = b.lkind) || decide (a.lfam ≠ b.lfam) ||
    separated a.patch b.patch || separated a.logical b.logical

theorem commutes_sound (checked : commutes a b = true) (env : Environment) :
    TranslationValidation.factorsCommute (TranslationValidation.groundFactor env a)
      (TranslationValidation.groundFactor env b) := by
  simp only [commutes, Bool.or_eq_true_iff, decide_eq_true_eq] at checked
  rcases checked with ((kind | family) | patch) | logical
  · exact Or.inl kind
  · exact Or.inr (fun same ↦ family (congrArg Prod.fst same))
  · exact Or.inr (fun same ↦ separated_sound patch env (congrArg (fun p ↦ p.2.1) same))
  · exact Or.inr (fun same ↦ separated_sound logical env (congrArg (fun p ↦ p.2.2) same))

def target (factors : LTarget) : Bool :=
  decide (factors.Pairwise (fun a b ↦ commutes a b = true))

theorem target_sound (checked : target factors = true) (env : Environment) :
    (TranslationValidation.groundTarget env factors).Pairwise
      TranslationValidation.factorsCommute := by
  have pairs := of_decide_eq_true checked
  simpa only [TranslationValidation.groundTarget, List.pairwise_map] using!
    pairs.imp (fun h ↦ commutes_sound h env)

def sameBound (required available : Bound) : Bool :=
  decide (required.name = available.name) &&
    decide (SymbolicLoopAffine.normal required.lower = SymbolicLoopAffine.normal available.lower) &&
    decide (SymbolicLoopAffine.normal required.upper = SymbolicLoopAffine.normal available.upper)

theorem normalized_eq (same : SymbolicLoopAffine.normal a = SymbolicLoopAffine.normal b)
    (env : Environment) : env.eval a = env.eval b := by
  have equal := congrArg (fun e ↦ env.eval e) same
  simpa only [Environment.eval, SymbolicLoopAffine.normal_eval] using! equal

theorem bound_sound (checked : sameBound required available = true) (env : Environment)
    (held : env.eval available.lower ≤ env.eval (.var available.name) ∧
      env.eval (.var available.name) < env.eval available.upper) :
    env.eval required.lower ≤ env.eval (.var required.name) ∧
      env.eval (.var required.name) < env.eval required.upper := by
  simp only [sameBound, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
  simpa only [checked.1.1, normalized_eq checked.1.2 env, normalized_eq checked.2 env] using! held

def scope (available required : List Bound) : Bool :=
  required.all (fun b ↦ available.any (sameBound b))

theorem scope_sound (checked : scope available required = true)
    (held : SymbolicSelectorRange.Holds env available) :
    SymbolicSelectorRange.Holds env required := by
  intro b member
  obtain ⟨a, present, checked⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked b member)
  exact bound_sound checked env (held a present)

def check (available : List Bound) (decls : List (String × String × Nat)) : Requirement → Bool
  | .measurement declaration factors =>
      decide (factors ≠ []) && decide (declaration ∈ decls) && target factors
  | .rotation ancillas records factors =>
      SymbolicSelectorRange.leq ancillas.lo ancillas.hi &&
        SymbolicSelectorRange.leq records.lo records.hi && decide (factors ≠ []) && target factors
  | .scope required => scope available required

theorem check_sound (checked : check available decls item = true)
    (held : SymbolicSelectorRange.Holds env available) : item.Holds env decls := by
  cases item with
  | measurement declaration factors =>
      simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
      exact ⟨checked.1.1, checked.1.2, target_sound checked.2 env⟩
  | rotation ancillas records factors =>
      simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
      exact ⟨SymbolicSelectorRange.leq_sound checked.1.1.1 env,
        SymbolicSelectorRange.leq_sound checked.1.1.2 env,
        by simpa [TranslationValidation.groundTarget] using! checked.1.2,
        target_sound checked.2 env⟩
  | scope required => exact scope_sound checked held

def admit (available : List Bound) (decls : List (String × String × Nat))
    (plan : List Requirement) : Bool := plan.all (check available decls)

theorem sound (checked : admit available decls plan = true)
    (held : SymbolicSelectorRange.Holds env available) : Holds env decls plan :=
  fun item member ↦ check_sound (List.all_eq_true.mp checked item member) held

theorem recursive_conditions
    (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (checked : admit available decls (ScopedConditionPlan.recursive d offset above) = true)
    (held : SymbolicSelectorRange.Holds env available) : d.Conditions env offset above decls :=
  ScopedConditionPlan.recursive_sound d (sound checked held)

#verify_clean separated_sound
#verify_clean commutes_sound
#verify_clean target_sound
#verify_clean normalized_eq
#verify_clean bound_sound
#verify_clean scope_sound
#verify_clean check_sound
#verify_clean sound
#verify_clean recursive_conditions

end FormalRV.Compile.ScopedConditionAdmission
