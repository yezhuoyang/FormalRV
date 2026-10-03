import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareCompareSweep
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

/-! The comparator's owned wires (the operands' three rails, the flag, the record band) — what
`HoareCompareContract.command_avoids` and the callers' avoidance lemmas are stated against — and
the three scalar values a caller's context carries.

RETIRED 2026-09-16: the relative-coordinate row (`family`, `family_vector`, `family_density`,
`placed_assumes`/`placed_ensures`, `requires_iff`, `state`) and its syntactic placement
(`HoareComparePlacement.row`).  `spec gidneyCompare` is `∀ base < dim . ∀α .` at spectator
scope now and its row lives in `HoareCompareCoherent`. -/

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
