import FormalRV.Compile.Lowering.Records.SymbolicLoopAffine
import FormalRV.Compile.Lowering.Records.SymbolicRecordLookup

/-!
# Containment of reader ranges in producer ranges

This module checks containment of a reader's lexical range in a producer's range (`Bound`, `Holds`,
`contains`, `contains_sound`). Bounds are natural indices, and equality of normalized expressions is
checked rather than inferred from samples (`leq`, `leq_sound`, `restored`, `restored_sound`). An
empty reader range has no admissible environment and cannot manufacture a writer.
-/

namespace FormalRV.Compile.SymbolicSelectorRange

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

structure Bound where
  name : String
  lower : IdxExpr
  upper : IdxExpr

def Holds (env : Environment) (scope : List Bound) : Prop :=
  ∀ b ∈ scope, env.eval b.lower ≤ env.eval (.var b.name) ∧
    env.eval (.var b.name) < env.eval b.upper

def restored (a : IdxExpr) : IdxExpr → Bool
  | .add (.sub source (.lit removed)) (.lit added) => a == source && decide (removed ≤ added)
  | _ => false

theorem restored_sound (accepted : restored a b = true) (env : Environment) :
    env.eval a ≤ env.eval b := by
  unfold restored at accepted
  split at accepted
  · obtain ⟨same, ordered⟩ := Bool.and_eq_true_iff.mp accepted
    have same := beq_iff_eq.mp same
    have ordered := of_decide_eq_true ordered
    subst a
    simp only [Environment.eval, nexpr_eval]
    omega
  · contradiction

def leq (a b : IdxExpr) : Bool :=
  let left := SymbolicRecordLookup.offset (SymbolicLoopAffine.normal a)
  let right := SymbolicRecordLookup.offset (SymbolicLoopAffine.normal b)
  ((left.1 == right.1 || left.1 == .lit 0) && decide (left.2 ≤ right.2)) || restored a b

theorem leq_sound (accepted : leq a b = true) (env : Environment) :
    env.eval a ≤ env.eval b := by
  rcases Bool.or_eq_true_iff.mp accepted with accepted | recovered
  case inr => exact restored_sound recovered env
  obtain ⟨same, ordered⟩ := Bool.and_eq_true_iff.mp accepted
  have ordered := of_decide_eq_true ordered
  have left := SymbolicRecordLookup.offset_eval (SymbolicLoopAffine.normal a)
    (fun name ↦ (env.vars.lookup name).getD 0) env.arrays
  have right := SymbolicRecordLookup.offset_eval (SymbolicLoopAffine.normal b)
    (fun name ↦ (env.vars.lookup name).getD 0) env.arrays
  rw [SymbolicLoopAffine.normal_eval] at left right
  change env.eval a = _ at left
  change env.eval b = _ at right
  rw [left, right]
  rcases Bool.or_eq_true_iff.mp same with same | zero
  · rw [beq_iff_eq.mp same]
    exact Nat.add_le_add_left ordered _
  · rw [beq_iff_eq.mp zero]
    simp only [nexpr_eval, Nat.zero_add]
    omega

def contains (scope : List Bound) (chosen lo hi : IdxExpr) : Bool :=
  (leq lo chosen && leq (.add chosen (.lit 1)) hi) ||
    scope.any (fun b ↦ chosen == .var b.name && leq lo b.lower && leq b.upper hi)

theorem contains_sound (accepted : contains scope chosen lo hi = true)
    (env : Environment) (valid : Holds env scope) :
    env.eval lo ≤ env.eval chosen ∧ env.eval chosen < env.eval hi := by
  rcases Bool.or_eq_true_iff.mp accepted with direct | bound
  · obtain ⟨lower, upper⟩ := Bool.and_eq_true_iff.mp direct
    have lower := leq_sound lower env
    have upper := leq_sound upper env
    change env.eval chosen + 1 ≤ env.eval hi at upper
    exact ⟨lower, by omega⟩
  · obtain ⟨b, member, checked⟩ := List.any_eq_true.mp bound
    obtain ⟨head, upper⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨equal, lower⟩ := Bool.and_eq_true_iff.mp head
    have equal := beq_iff_eq.mp equal
    rw [equal]
    exact ⟨(leq_sound lower env).trans (valid b member).1,
      (valid b member).2.trans_le (leq_sound upper env)⟩

#verify_clean leq_sound
#verify_clean restored_sound
#verify_clean contains_sound

end FormalRV.Compile.SymbolicSelectorRange
