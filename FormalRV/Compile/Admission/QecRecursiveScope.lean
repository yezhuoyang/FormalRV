import FormalRV.Compile.Lowering.Records.CallSubstitution
import FormalRV.Compile.Index.IndexScope

/-!
# Control flow protecting a zero-cost recursive reservation

This module checks, on QEC syntax and without expanding calls or choosing parameter values, that every
recursive self-call is reached only with a positive scalar rank. `zeroAtZero` recognises a loop bound that
vanishes when the rank is zero (`zeroAtZero_sound`); `check` walks the emitted body, and `positive` and
`recursive_call_active` show that every call site it reaches (`Reaches`) has a nonzero rank. Runtime guards
cannot establish a positive rank, because their bodies are reserved on both outcomes; a parameter loop can
establish it when its upper bound vanishes at zero.
-/

namespace FormalRV.Compile.QecRecursiveScope
open FormalRV.QParamQEC.Syntax TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)

def zeroAtZero (rank : String) (e : IdxExpr) : Bool :=
  CallSubstitution.index [(rank, .lit 0)] e == .lit 0

theorem zeroAtZero_sound (checked : zeroAtZero rank e = true) (env : Environment)
    (zero : env.eval (.var rank) = 0) : env.eval e = 0 := by
  have same : CallSubstitution.index [(rank, .lit 0)] e = .lit 0 := by
    simpa [zeroAtZero] using! checked
  have value := CallSubstitution.index_eval env [(rank, .lit 0)] e
  rw [same] at value
  have scalars : (fun n ↦
      (((rank, 0) :: env.vars).lookup n).getD 0) =
      (fun n ↦ (env.vars.lookup n).getD 0) := by
    funext n
    by_cases h : n = rank
    · subst n
      simpa [Environment.eval, nexpr_eval, List.lookup] using! zero.symm
    · simp [List.lookup, beq_eq_false_iff_ne.mpr h]
  simpa only [CallSubstitution.bind, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, Environment.eval, nexpr_eval, scalars] using! value.symm

def check (self rank : String) (active : Bool) : Prog → Bool
  | .skip | .stmt _ => true
  | .seq a b => check self rank active a && check self rank active b
  | .guard _ b => check self rank active b
  | .forRange v _ hi b => v != rank && check self rank (active || zeroAtZero rank hi) b
  | .call name _ => name != self || active

/-- A call site reached while traversing one actual emitted body. Calls are leaves here;
each callee is checked in its own entry environment. Guards retain their entire reservation. -/
inductive Reaches (name : String) (args : List IdxExpr) (siteEnv : Environment) :
    Environment → Prog → Prop where
  | call : Reaches name args siteEnv siteEnv (.call name args)
  | left : Reaches name args siteEnv env a → Reaches name args siteEnv env (.seq a b)
  | right : Reaches name args siteEnv env b → Reaches name args siteEnv env (.seq a b)
  | guard : Reaches name args siteEnv env b → Reaches name args siteEnv env (.guard ss b)
  | loop (lower : env.eval lo ≤ i) (upper : i < env.eval hi) :
      Reaches name args siteEnv { env with vars := (v, i) :: env.vars } b →
      Reaches name args siteEnv env (.forRange v lo hi b)

theorem positive (checked : check self rank active body = true)
    (reached : Reaches self args siteEnv env body)
    (enabled : active = true → 0 < env.eval (.var rank)) :
    0 < siteEnv.eval (.var rank) := by
  induction reached generalizing active with
  | call =>
      simp only [check, bne_self_eq_false, Bool.false_or] at checked
      exact enabled checked
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp checked).1 enabled
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp checked).2 enabled
  | guard _ ih => exact ih checked enabled
  | @loop i env b v lo hi lower upper inside ih =>
      obtain ⟨fresh, child⟩ := Bool.and_eq_true_iff.mp checked
      have different : rank ≠ v := Ne.symm (by simpa using! fresh)
      apply ih child
      intro activeChild
      have rankKept :
          ({ env with vars := (v, i) :: env.vars } : Environment).eval (.var rank) =
            env.eval (.var rank) := by
        simp [Environment.eval, nexpr_eval, List.lookup, beq_eq_false_iff_ne.mpr different]
      rw [rankKept]
      rcases Bool.or_eq_true_iff.mp activeChild with parent | introduced
      · exact enabled parent
      · by_contra notPositive
        have zero : env.eval (.var rank) = 0 := by omega
        have vanished := zeroAtZero_sound introduced env zero
        omega

theorem recursive_call_active (checked : check self rank false body = true)
    (reached : Reaches self args siteEnv env body) :
    (some rank).any (fun name ↦ siteEnv.eval (.var name) == 0) = false := by
  have h := positive checked reached (by simp)
  simpa using! (show siteEnv.eval (.var rank) ≠ 0 by omega)

#verify_clean zeroAtZero_sound
#verify_clean positive
#verify_clean recursive_call_active
end FormalRV.Compile.QecRecursiveScope
