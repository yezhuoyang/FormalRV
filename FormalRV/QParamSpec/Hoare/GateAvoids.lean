import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.QParamSpec.GateLocality

/-!
# Gate footprints in the command frame rule

This module reuses a reversible gate's footprint in the shared command frame rule:
`ComAvoids.gateCom` shows that a gate command avoids every wire the gate does not touch. Both paper
lanes use it.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail

theorem ComAvoids.gateCom (dim q : Nat) (g : Gate) (h : gIn (q ≠ ·) g) :
    ComAvoids q (gateCom dim g) := by
  induction g with
  | I => exact .cskip
  | X x => exact .embedU _ h
  | CX a b => exact .embedU _ ((BaseUCom.fresh_CNOT q a b).mp h)
  | CCX a b c => exact .embedU _ ((BaseUCom.fresh_CCX q a b c).mp h)
  | seq a b iha ihb => exact .useq (iha h.1) (ihb h.2)

#verify_clean ComAvoids.gateCom

end FormalRV.QParamSpec.Hoare
