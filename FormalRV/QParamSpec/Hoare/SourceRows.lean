import FormalRV.QParamSpec.Hoare.Record.RecordColumns

/-!
# Source-owned row judgments

This module defines the row judgments `SourceRowAt`, `SourceRow`, `SourcePreparedAt` and
`SourceSemanticAt`, with the columns `sourceStateColumn` and `sourceClassicalColumn`; every condition
comes from the reflected `SpecBlock` itself. Absent clauses reduce to the plain judgments
(`sourceRowAt_none` and its companions). Present clauses select both the quantum and the classical
postcondition (`sourceRowAt_some`, `sourceRowAt_prepared`); outcome bounds still concern the actual
complete output (`sourceSemantic_outcomes`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning

noncomputable def SourceRowAt (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop := RecordRows.At b.given b de fuel c dim C

noncomputable def SourceRow (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop := RecordRows.Row b.given b de fuel c dim C

noncomputable def SourcePreparedAt (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop := RecordRows.Prepared b.given b de fuel c dim C

noncomputable def SourceSemanticAt (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop := RecordRows.Semantic b.given b de fuel c dim C

noncomputable def sourceStateColumn (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop := RecordRows.PreparedColumn b.given b de fuel c dim C

noncomputable def sourceClassicalColumn (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop := RecordRows.ClassicalColumn b.given b de fuel c dim C

theorem sourceRowAt_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (hg : b.given = none) :
    SourceRowAt b de fuel c dim C ↔ BlockAt b de fuel c dim C := by
  simp only [SourceRowAt, hg, RecordRows.at_none]

theorem sourceRow_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (hg : b.given = none) :
    SourceRow b de fuel c dim C ↔ Block b de fuel c dim C := by
  simp only [SourceRow, hg, RecordRows.row_none]

theorem sourcePreparedAt_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (hg : b.given = none) :
    SourcePreparedAt b de fuel c dim C ↔ PreparedAt b de fuel c dim C := by
  simp only [SourcePreparedAt, hg, RecordRows.prepared_none]

theorem sourceSemanticAt_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (hg : b.given = none) :
    SourceSemanticAt b de fuel c dim C ↔ SemanticAt b de fuel c dim C := by
  simp only [SourceSemanticAt, hg, RecordRows.semantic_none]

theorem sourceStateColumn_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (hg : b.given = none) :
    sourceStateColumn b de fuel c dim C ↔ specTriple b de fuel c dim C := by
  simp only [sourceStateColumn, hg, RecordRows.preparedColumn_none]

theorem sourceClassicalColumn_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (hg : b.given = none) :
    sourceClassicalColumn b de fuel c dim C ↔ specCregOf b de fuel c dim C := by
  simp only [sourceClassicalColumn, hg, RecordRows.classicalColumn_none]

theorem sourceRowAt_some (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (given : Band × SExpr) (hg : b.given = some given) :
    SourceRowAt b de fuel c dim C ↔ ExactAssertion b.assumes ∧
      Triple (StateAssertionHolds de fuel c dim b.assumes) C
        (ConditionalPost de fuel c dim given b.ensures) := by
  simp only [SourceRowAt, hg, RecordRows.At]

theorem sourceRowAt_prepared {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim}
    (hinit : ∀ pre, b.assumes = some pre →
      StateAssertionHolds de fuel c dim b.assumes (PreparedState de fuel c dim pre))
    (row : SourceRowAt b de fuel c dim C) : SourcePreparedAt b de fuel c dim C := by
  unfold SourceRowAt at row
  unfold SourcePreparedAt
  cases hg : b.given with
  | none =>
      simp only [hg] at row
      exact preparedAt_of_blockAt b de fuel c dim C (fun pre hp ↦ (hinit pre hp).1) row
  | some given =>
      simp only [hg] at row
      exact RecordRows.prepared_of_row hinit row

theorem sourceSemantic_outcomes {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} (row : SourceSemanticAt b de fuel c dim C) :
    InvariantTriple ValidState (StateAssertionHolds de fuel c dim b.assumes) C
      (specOutcomes b de fuel c dim) := RecordRows.semantic_outcomes row

theorem sourceStateColumn_classical {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} {given : Band × SExpr} (hg : b.given = some given)
    (rows : sourceStateColumn b de fuel c dim C) : sourceClassicalColumn b de fuel c dim C := by
  unfold sourceStateColumn at rows
  unfold sourceClassicalColumn
  rw [hg] at rows ⊢
  exact RecordRows.preparedColumn_classical rows

#verify_clean sourceRowAt_none
#verify_clean sourceRow_none
#verify_clean sourcePreparedAt_none
#verify_clean sourceSemanticAt_none
#verify_clean sourceStateColumn_none
#verify_clean sourceClassicalColumn_none
#verify_clean sourceRowAt_some
#verify_clean sourceRowAt_prepared
#verify_clean sourceSemantic_outcomes
#verify_clean sourceStateColumn_classical

end FormalRV.QParamSpec.Hoare
