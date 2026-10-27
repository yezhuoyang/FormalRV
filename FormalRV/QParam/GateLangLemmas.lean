import FormalRV.QParam.GateLang
import FormalRV.Core.Symbolic.EvalSimpEnvSet
import FormalRV.Verifier.ProofGate

/-!
# Shared `gateShift` and `GExpr.eval` lemmas

This module proves, once and in the namespace of `FormalRV/QParam/GateLang.lean`, that a zero `gateShift`
is the identity on gates (`gateShift_zero`) and a nonzero one is not (`gateShift_succ_ne`). It also
re-exports the variable-lookup lemmas `eval_var_cons_ne` and `eval_var_cons_self` from
`FormalRV.Symbolic.NExpr`. Consumers in `QParam/`, `Examples/` and `Shor/ProgramAdapters/` import them
from here.
-/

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

-- the three variable-lookup facts every loop-body proof needs are stated ONCE on the carrier (`Core/Symbolic/EvalSimpEnvSet.lean`, members of `nexpr_env`); this module used to prove its own copies
export FormalRV.Symbolic.NExpr (eval_var_cons_ne eval_var_cons_self)

/-- AND A NONZERO SHIFT IS NOT THE IDENTITY, so `gateShift_zero` is not `gateShift`'s only law. -/
theorem gateShift_succ_ne : gateShift 1 (Gate.X 0) ≠ Gate.X 0 := by decide

/-! ## The CI gates the deleted copies used to carry, now carried once. -/

#verify_clean FormalRV.Shor.Program.GateLang.gateShift_zero
#verify_clean FormalRV.Symbolic.NExpr.eval_var_cons_ne

end FormalRV.Shor.Program.GateLang
