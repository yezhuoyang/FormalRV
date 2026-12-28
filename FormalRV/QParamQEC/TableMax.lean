import FormalRV.QParamQEC.IdxRead
import FormalRV.Verifier.ProofGate
import Mathlib.Order.Lattice.Nat

/-!
# Semantics of the QEC table maximum

This module gives the exact semantics of the QEC table maximum `tableMaximum` and the compiler's
table-bound rule: every entry below the bound is at most the maximum (`entry_le`), which is the
least such value (`least`) and is monotone in the bound (`monotone`, `empty`, `singleton`).
`eval_entry_bound` and `eval_bound_mono` lift these laws to `IdxExpr` evaluation, and
`parse_control`, `empty_control`, `malformed_control` and `spike_control` are concrete controls.
-/

namespace FormalRV.QParamQEC.TableMax

open FormalRV.QEC.Parametric FormalRV.Core.Symbolic

theorem entry_le (table : Nat → Nat) (bound i : Nat) (h : i < bound) :
    table i ≤ tableMaximum table bound := by
  induction bound with
  | zero => omega
  | succ bound ih =>
      rw [tableMaximum]
      by_cases hi : i < bound
      · exact (ih hi).trans (Nat.le_max_left _ _)
      · have he : i = bound := by omega
        subst i
        exact Nat.le_max_right _ _

theorem least (table : Nat → Nat) (bound upper : Nat)
    (h : ∀ i < bound, table i ≤ upper) : tableMaximum table bound ≤ upper := by
  induction bound with
  | zero => exact Nat.zero_le _
  | succ bound ih =>
      exact max_le (ih (fun i hi ↦ h i (by omega))) (h bound (by omega))

theorem monotone (table : Nat → Nat) (h : a ≤ b) :
    tableMaximum table a ≤ tableMaximum table b :=
  least table a _ (fun i hi ↦ entry_le table b i (lt_of_lt_of_le hi h))

theorem empty (table : Nat → Nat) : tableMaximum table 0 = 0 := rfl

theorem singleton (table : Nat → Nat) : tableMaximum table 1 = table 0 := by
  simp [tableMaximum]

theorem eval_entry_bound (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv)
    (name : String) (index upper : IdxExpr)
    (h : index.eval env arrays ≤ upper.eval env arrays) :
    (IdxExpr.arr name index).eval env arrays ≤
      (IdxExpr.tableMax name (.add upper (.lit 1))).eval env arrays := by
  -- the one carrier: the table read and the table maximum are rewritten by their equations
  -- first (the former definition reduced them by `exact` alone)
  rw [IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_add, IdxExpr.eval_lit]
  exact entry_le _ _ _ (Nat.lt_succ_of_le h)

theorem eval_bound_mono (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv)
    (name : String) (a b : IdxExpr) (h : a.eval env arrays ≤ b.eval env arrays) :
    (IdxExpr.tableMax name a).eval env arrays ≤ (IdxExpr.tableMax name b).eval env arrays :=
  monotone _ h

theorem parse_control :
    parseIdx "tablemax(synthAnc, n + 2)" =
      some (.tableMax "synthAnc" (.add (.var "n") (.lit 2))) := by decide +kernel

theorem empty_control : (IdxExpr.tableMax "missing" (.lit 0)).eval (fun (_ : String) ↦ 0) [] = 0 :=
  rfl

theorem malformed_control :
    parseIdx "tablemax(synthAnc)" = none ∧
    parseIdx "tablemax(synthAnc, n, 3)" = none ∧
    parseIdx "tablemax(synthAnc, n))" = none := by decide +kernel

theorem spike_control : tableMaximum (fun i ↦ if i = 1 then 19 else 2) 3 = 19 := by decide

#verify_clean entry_le
#verify_clean least
#verify_clean monotone
#verify_clean empty
#verify_clean singleton
#verify_clean eval_entry_bound
#verify_clean eval_bound_mono
#verify_clean parse_control
#verify_clean empty_control
#verify_clean malformed_control
#verify_clean spike_control

end FormalRV.QParamQEC.TableMax
