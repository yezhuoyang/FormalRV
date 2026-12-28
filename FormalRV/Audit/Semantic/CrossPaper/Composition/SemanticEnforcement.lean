import FormalRV.Audit.Semantic.Shared.Composition.SemanticEnforcement

/-!
# The three top outcomes rows are conjunctions

The parsed top `outcomes` rows of Gidney2025, GidneyEkera2021 and CainXu2026 are each a conjunction
inside `Pr[ … ]` (`g25_outcomes_is_a_conjunction`, `ge21_outcomes_is_a_conjunction`,
`cx26_outcomes_is_a_conjunction`): a source edit that flattens a row back to a bare comparison fails
here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.SemanticEnforcement

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix

open FormalRV.SQIRPort (MultiplyCircuitProperty ModMulImpl)

/-! ### The parsed rows

An all-zero record satisfies `ehGoodPair` at `j = k = 0`, so a bare `Pr[ goodPair ] ≥ 1/8` row is
met by a program that computes nothing; each row's nonzero-first-word conjunct rules that out. These
pins fail if a row is flattened back to a bare comparison. -/

qparmspec_def g25Top  from "FormalRV/Audit/Gidney2025/Gidney2025.prog"      for "gidney2025"
qparmspec_def ge21Top from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"     for "ge2021Ideal"
qparmspec_def cx26Top from "FormalRV/Audit/CainXu2026/CainXu2026.prog"      for "cainxu2026"

theorem g25_outcomes_is_a_conjunction :
    ∃ l r op b, g25Top.outcomes = Outcomes.prPred (SProp'.and l r) op b := ⟨_, _, _, _, rfl⟩

theorem ge21_outcomes_is_a_conjunction :
    ∃ l r op b, ge21Top.outcomes = Outcomes.prPred (SProp'.and l r) op b := ⟨_, _, _, _, rfl⟩

theorem cx26_outcomes_is_a_conjunction :
    ∃ l r op b, cx26Top.outcomes = Outcomes.prPred (SProp'.and l r) op b := ⟨_, _, _, _, rfl⟩

end FormalRV.Audit.SemanticEnforcement
