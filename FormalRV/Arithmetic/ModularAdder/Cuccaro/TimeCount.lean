import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroModularAddDefinitions
import FormalRV.Arithmetic.Cuccaro.CuccaroVariantsResource

/-!
# T-count of the Cuccaro/SQIR-style modular adder

This module states the T-counts of the Cuccaro/SQIR-style modular add-constant gates, re-surfacing the
closed forms proved in `Cuccaro.CuccaroVariantsResource`. `tcount_cuccaro_style_modAddConst_clean_gate`
and `tcount_cuccaro_style_controlledModAddConst_gate` show that `tcount` of
`sqir_style_modAddConst_clean_gate` and of `sqir_style_controlledModAddConst_gate` is `56 * bits`, and `0`
in the identity case `c = 0`. The counts walk the same gates whose correctness is proved, and they agree
with the multiplier's proved `112 * bits^2 = 2 * bits * (56 * bits)` in `ModMult`.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-- **THE Cuccaro-style clean modular add-constant gate: T-count = 56·bits**
(0 in the dispatched `c = 0` identity case). -/
theorem tcount_cuccaro_style_modAddConst_clean_gate (bits N c : Nat) :
    tcount (sqir_style_modAddConst_clean_gate bits N c)
      = if c = 0 then 0 else 56 * bits :=
  tcount_sqir_style_modAddConst_clean_gate bits N c

/-- **The CONTROLLED Cuccaro-style modular add-constant gate: T-count =
56·bits** (0 for `c = 0`) — the per-bit primitive whose `bits`-fold forward +
uncompute composition is ModMult's proven `112·bits²`. -/
theorem tcount_cuccaro_style_controlledModAddConst_gate
    (bits q_start N c controlIdx flagPos : Nat) :
    tcount (sqir_style_controlledModAddConst_gate bits q_start N c controlIdx flagPos)
      = if c = 0 then 0 else 56 * bits :=
  tcount_sqir_style_controlledModAddConst_gate bits q_start N c controlIdx flagPos

end FormalRV.Arithmetic
