/-
  FormalRV.QParam.GateLangLemmas
  ══════════════════════════════════════════════════════════════════════════════════════════════
  **THE `gateShift` / `GExpr.eval` MICRO-LEMMAS — one copy each.**

  ## ⚠⚠⚠ WHY THIS FILE EXISTS

  Two facts that every lowering column needs were re-proved once per column:

  | lemma | copies before | where |
  |---|---|---|
  | `gateShift_zero`    | 4 | `QParam/ExD_CtrlEmbedIte`, `QParam/ExI_Adder`, `Shor/ProgramAdapters/GE2021/QROM/LeafBridge`, `Shor/ProgramAdapters/Semantics/Gate/CircTwoRailBridge` |
  | `eval_var_cons_ne`  | 4 | `Examples/Shor/Structure`, `QParam/Ex1_ParallelH`, `QParam/ExH_QFT`, `Shor/ProgramAdapters/GE2021/IdealQFT/UnlookupChannel` |

  Each set proves ONE proposition; the copies differ only in binder names and in whether the
  induction is written with `simp`, `show`+`rw`, or `rfl`.  Two of the `eval_var_cons_ne` copies
  are `private`, which is how four copies of a one-line `simp` survived a name census.

  ## ★ WHY IT LIVES HERE

  `gateShift` and `GExpr.eval` are both fixed by `FormalRV/QParam/GateLang.lean`, and this file
  imports that and nothing else, so it sits directly above the definitions and below every
  consumer (`QParam/`, `Examples/`, `Shor/ProgramAdapters/`).  It shares `GateLang.lean`'s
  namespace, so a consumer already inside `FormalRV.Shor.Program.GateLang` — or already `open`ing
  it, which every consumer is — picks the lemmas up unqualified and needs no call-site edit.
-/
import FormalRV.QParam.GateLang
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.Program.GateLang

open FormalRV.Framework

/-- **A ZERO SHIFT IS THE IDENTITY ON GATES.**  `gateShift` adds its offset on the LEFT of every
wire index, so this is `Nat.zero_add` at each leaf and the IH at `seq`. -/
theorem gateShift_zero (g : Gate) : gateShift 0 g = g := by
  induction g with
  | I => rfl
  | X q => simp [gateShift]
  | CX a b => simp [gateShift]
  | CCX a b c => simp [gateShift]
  | seq a b iha ihb => simp [gateShift, iha, ihb]

/-- **A `cons` UNDER A DIFFERENT NAME IS INVISIBLE TO A VARIABLE READ.**  `GExpr.eval` looks a
variable up with `List.find?`, so a leading binding for a different name is skipped. -/
theorem eval_var_cons_ne {v w : String} (h : (v == w) = false) (m : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var w).eval ((v, m) :: env) aenv = (GExpr.var w).eval env aenv := by
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?, h]

/-! ## ⚠ ANTI-VACUITY — both hypotheses are load-bearing. -/

/-- ⚠ A `cons` under the SAME name SHADOWS, so the `(v == w) = false` hypothesis is not decoration. -/
theorem eval_var_cons_self (v : String) (m : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var v).eval ((v, m) :: env) aenv = m := by
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?]

/-- ⚠ AND A NONZERO SHIFT IS NOT THE IDENTITY, so `gateShift_zero` is not `gateShift`'s only law. -/
theorem gateShift_succ_ne : gateShift 1 (Gate.X 0) ≠ Gate.X 0 := by decide

/-! ## The CI gates the deleted copies used to carry, now carried once. -/

#verify_clean FormalRV.Shor.Program.GateLang.gateShift_zero
#verify_clean FormalRV.Shor.Program.GateLang.eval_var_cons_ne

end FormalRV.Shor.Program.GateLang
