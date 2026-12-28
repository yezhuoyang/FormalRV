import FormalRV.QParamSpec.Programs

/-!
# Deutsch–Jozsa demo instances and regression guards

This module instantiates the Deutsch–Jozsa program `FormalRV.QParamSpec.Programs.dj` with the oracle
gadgets `exerciseGadgets` at `n = 3`: `balancedEnv` (`a = 1`) and `constantEnv` (`a = 0`), giving
the circuits `djBalancedInst` and `djConstantInst`. The oracle `f_a(x) = a·x mod 2` is constant when
`a = 0` and balanced otherwise, so one parametric oracle covers the whole promise class. Its
`#guard` checks (well-formed calls, scoping, non-empty and distinct instances) run the untrusted
evaluator and are regression guards, not proofs.
-/

open FormalRV.QParamSpec

namespace FormalRV.Examples.DJ.Demo

open FormalRV.QParam.GateLang
open FormalRV.QParam.GateLang.GExpr FormalRV.QParam.GateLang.Circ
open FormalRV.QParamSpec.Programs (dj)
open FormalRV.QParamSpec.Oracles (exerciseGadgets)

set_option autoImplicit false
set_option relaxedAutoImplicit false

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-- `n = 3`, records at 4.  `a = 1` ⟹ balanced (`f(x) = x₀`). -/
def balancedEnv : VarEnv := [("n", 3), ("a", 1), ("rec", 4)]
/-- `n = 3`, records at 4.  `a = 0` ⟹ constant (`f ≡ 0`). -/
def constantEnv : VarEnv := [("n", 3), ("a", 0), ("rec", 4)]

def djBalancedInst : Circ := Circ.instantiate exerciseGadgets [] 64 balancedEnv dj
def djConstantInst : Circ := Circ.instantiate exerciseGadgets [] 64 constantEnv dj

/-! ## Regression guards — untrusted evaluator, not proofs -/

#guard rep "DJ: calls well-formed" (dj.callsWellFormed exerciseGadgets)
#guard rep "DJ: well-scoped" (dj.wellScoped ["n", "a", "rec"] [])
#guard rep "DJ: balanced instance emits" (!(Circ.wires balancedEnv [] djBalancedInst).isEmpty)

-- The oracle parameter is live: the two instances are different circuits.
#guard rep "DJ: balanced ≠ constant" (djBalancedInst != djConstantInst)

-- The balanced oracle really touches the target wire `n = 3`; the constant one does not
-- (its `ite` takes the empty branch at every bit, so no CNOT is emitted at all).
#guard rep "DJ: balanced oracle touches the target"
  ((Circ.wires balancedEnv [] djBalancedInst).contains 3)

-- Exactly `n` measurements in both — the read loop, and nothing else, measures.
#guard rep "DJ: exactly n measurements (balanced)"
  ((Circ.cost balancedEnv [] djBalancedInst).meas == 3)
#guard rep "DJ: exactly n measurements (constant)"
  ((Circ.cost constantEnv [] djConstantInst).meas == 3)

-- No `prim` anywhere: the instantiated program is fully elaborated (no residual call either).
#guard rep "DJ: fully elaborated (no residual call)" (!djBalancedInst.hasCall)

end FormalRV.Examples.DJ.Demo
