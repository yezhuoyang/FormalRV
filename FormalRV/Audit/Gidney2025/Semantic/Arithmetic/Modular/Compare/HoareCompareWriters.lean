import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareSweep
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

/-!
# Comparator's owned wires and context values

This module defines the comparator's owned wires `owned` (the operands' three rails, the flag and, before
the release, the record band), against which `HoareCompareContract.command_avoids` and the callers'
avoidance lemmas are stated, and `Values`, the three scalar values a caller's context carries. The
comparator's row is in `HoareCompareCoherent`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareCompareWriters

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail

def Values (c : Ctx) (n cb dim : Nat) : Prop :=
  c.lookupVar "n" = (n : ℂ) ∧ c.lookupVar "cb" = (cb : ℂ) ∧ c.lookupVar "dim" = (dim : ℂ)

/-- the wires the comparator placed at `off` owns; the record band only before the release -/
def owned (off n cb : Nat) (phased : Bool) : List Nat :=
  ((strideWires off 3 n ++ strideWires (off + 1) 3 n) ++ strideWires (off + 2) 3 n) ++
    [off + (3 * n + 2)] ++
    (if phased then [] else strideWires cb 1 n)

end FormalRV.Audit.Gidney2025.HoareCompareWriters
