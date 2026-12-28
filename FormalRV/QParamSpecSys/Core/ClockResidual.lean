import FormalRV.Compile.Index.IndexNormalization
import FormalRV.Compile.Lowering.Loops.LoopReservation

/-!
# Additive clock decomposition

This module gives the additive clock decomposition used before release-endpoint analysis: `add` and
`residual`, with `add_eval`, `residual_eval`, `guarded_max` and `guarded_residual_max`. A successful
decomposition is exact for every scalar and table environment, and no rule cancels through truncated
subtraction.
-/
namespace FormalRV.QParamSpecSys.ClockResidual
open FormalRV.QEC.Parametric

def add (a b : IdxExpr) : IdxExpr := match a, b with
  | .lit x, .lit y => .lit (x + y)
  | .lit 0, y => y
  | x, .lit 0 => x
  | .add x (.lit m), .lit n => .add x (.lit (m + n))
  | .lit n, .add x (.lit m) => .add x (.lit (m + n))
  | x, y => .add x y

theorem add_eval (a b : IdxExpr) (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    (add a b).eval env arrays = a.eval env arrays + b.eval env arrays := by
  unfold add
  split <;> simp [nexpr_eval, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def residual (origin time : IdxExpr) : Option IdxExpr :=
  if time == origin then some (.lit 0) else
  match time, origin with
  | .lit t, .lit base => if base ≤ t then some (.lit (t - base)) else none
  | _, .lit 0 => some time
  | .add a b, .add c d =>
    if a == c then residual d b else
    if a == d then residual c b else
    if b == c then residual d a else
    if b == d then residual c a else
    match residual origin a with
    | some rest => some (add rest b)
    | none => (residual origin b).map (add a)
  | .add a b, _ =>
    match residual origin a with
    | some rest => some (add rest b)
    | none => (residual origin b).map (add a)
  | _, _ => none
termination_by structural time

theorem residual_eval (origin time rest : IdxExpr)
    (accepted : residual origin time = some rest)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    time.eval env arrays = origin.eval env arrays + rest.eval env arrays := by
  fun_induction residual origin time generalizing rest
  all_goals simp_all only [beq_iff_eq,
    Option.some.injEq, Option.map_eq_some_iff, nexpr_eval]
  all_goals first | omega |
    aesop (add simp [add_eval, nexpr_eval]) (add safe tactic (by omega))

theorem guarded_max (base duration enabled : Nat) (boolean : enabled ≤ 1) :
    max base (enabled * (base + duration)) = base + enabled * duration := by
  have cases : enabled = 0 ∨ enabled = 1 := by omega
  rcases cases with rfl | rfl <;> simp

theorem guarded_residual_max (origin finish duration enabled : IdxExpr)
    (decomposed : residual origin finish = some duration)
    (boolean : FormalRV.Compile.LoopReservation.atMostOne enabled = true)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    max (origin.eval env arrays) (enabled.eval env arrays * finish.eval env arrays) =
      origin.eval env arrays + enabled.eval env arrays * duration.eval env arrays := by
  rw [residual_eval origin finish duration decomposed env arrays]
  exact guarded_max _ _ _ (FormalRV.Compile.LoopReservation.atMostOne_sound boolean env arrays)

#verify_clean add_eval
#verify_clean residual_eval
#verify_clean guarded_max
#verify_clean guarded_residual_max
end FormalRV.QParamSpecSys.ClockResidual
