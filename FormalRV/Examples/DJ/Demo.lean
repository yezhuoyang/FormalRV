/-
  FormalRV.Examples.DJ.Demo — DEUTSCH–JOZSA: demo instances and regression guards.
  Program: `FormalRV.QParamSpec.Programs.dj`.  Oracle: `FormalRV.QParamSpec.Oracles.exerciseGadgets` (`djOracle`).
  Spec: `FormalRV/QParamSpec/SPECS.md` §1.  Maths: `FormalRV/QParamSpec/TUTORIAL.tex` §1.

  ★ ONE PARAMETRIC ORACLE FOR THE WHOLE PROMISE CLASS.  `f_a(x) = a·x mod 2` is a linear
  functional on 𝔽₂ⁿ, hence identically zero or exactly 2-to-1:
      a = 0  ⟹  f ≡ 0        CONSTANT
      a ≠ 0  ⟹  f BALANCED   (|f⁻¹(1)| = 2^{n-1})
  So the spec's `W` is a condition on a NUMBER, and the two `N` witnesses are `a = 0` and `a = 1`.
-/
import FormalRV.QParamSpec.Programs
open FormalRV.QParamSpec

namespace FormalRV.Examples.DJ.Demo

open FormalRV.Shor.Program.GateLang
open GExpr Circ
open FormalRV.QParamSpec.Programs (dj)
open FormalRV.QParamSpec.Oracles (exerciseGadgets)

set_option autoImplicit false
set_option relaxedAutoImplicit false

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-- `n = 3`, records at 4.  `a = 1` ⟹ BALANCED (`f(x) = x₀`). -/
def balancedEnv : VarEnv := [("n", 3), ("a", 1), ("rec", 4)]
/-- `n = 3`, records at 4.  `a = 0` ⟹ CONSTANT (`f ≡ 0`). -/
def constantEnv : VarEnv := [("n", 3), ("a", 0), ("rec", 4)]

def djBalancedInst : Circ := Circ.instantiate exerciseGadgets [] 64 balancedEnv dj
def djConstantInst : Circ := Circ.instantiate exerciseGadgets [] 64 constantEnv dj

/-! ## Regression guards — untrusted evaluator, NOT proofs -/

#guard rep "DJ: calls well-formed" (dj.callsWellFormed exerciseGadgets)
#guard rep "DJ: well-scoped" (dj.wellScoped ["n", "a", "rec"] [])
#guard rep "DJ: balanced instance emits" (!(Circ.wires balancedEnv [] djBalancedInst).isEmpty)

-- ⚠ THE ORACLE PARAMETER IS LIVE: the two instances are DIFFERENT circuits.
#guard rep "DJ: balanced ≠ constant" (djBalancedInst != djConstantInst)

-- The balanced oracle really touches the target wire `n = 3`; the constant one does NOT
-- (its `ite` takes the empty branch at every bit, so no CNOT is emitted at all).
#guard rep "DJ: balanced oracle touches the target"
  ((Circ.wires balancedEnv [] djBalancedInst).contains 3)

-- Exactly `n` measurements in both — the read loop, and nothing else, measures.
#guard rep "DJ: exactly n measurements (balanced)"
  ((Circ.cost balancedEnv [] djBalancedInst).meas == 3)
#guard rep "DJ: exactly n measurements (constant)"
  ((Circ.cost constantEnv [] djConstantInst).meas == 3)

-- ⚠ NO `prim` ANYWHERE: the instantiated program is fully elaborated (no residual call either).
#guard rep "DJ: fully elaborated (no residual call)" (!djBalancedInst.hasCall)

end FormalRV.Examples.DJ.Demo
