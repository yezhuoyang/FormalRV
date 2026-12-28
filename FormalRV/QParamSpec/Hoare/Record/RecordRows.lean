import FormalRV.QParamSpec.Hoare.Record.RecordAssertion

/-!
# Row judgments with an optional record condition

This module adapts the row judgments to a condition supplied by the source layer: `At`, `Row`,
`Prepared`, `PreparedColumn` and `Semantic` take an `Option (Band × SExpr)`. An absent condition is
definitionally the plain judgment (`at_none`, `row_none` and companions). A present condition
selects the branch postcondition and does not also require the unconditional pure-state
postcondition (`prepared_of_row`, `semantic_of_comOK`, `semantic_branch`); outcomes always use the
full output (`semantic_outcomes`). The source field and parser are integrated separately; these
adapters alone prove no source row.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordRows

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.BaseComCPTP

noncomputable def At (condition : Option (Band × SExpr)) (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) : Prop :=
  match condition with
  | none => BlockAt b de fuel c dim C
  | some given => ExactAssertion b.assumes ∧
      Triple (StateAssertionHolds de fuel c dim b.assumes) C
        (ConditionalPost de fuel c dim given b.ensures)

noncomputable def Row (condition : Option (Band × SExpr)) (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c (fun cc ↦
    SProp'.holds de fuel cc b.requires → At condition b de fuel cc dim C)

noncomputable def Prepared (condition : Option (Band × SExpr)) (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) : Prop :=
  match condition with
  | none => PreparedAt b de fuel c dim C
  | some given => ExactAssertion b.assumes ∧
      Triple (PreparedInput de fuel c dim b.assumes) C
        (ConditionalPost de fuel c dim given b.ensures)

noncomputable def PreparedColumn (condition : Option (Band × SExpr)) (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) : Prop :=
  match condition with
  | none => specTriple b de fuel c dim C
  | some given => underBinders de fuel b.binders c (fun cc ↦
      Prepared (some given) b de fuel cc dim C)

noncomputable def Semantic (condition : Option (Band × SExpr)) (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) : Prop :=
  match condition with
  | none => SemanticAt b de fuel c dim C
  | some given => ExactAssertion b.assumes ∧ ExactAssertion b.ensures ∧
      InvariantTriple ValidState (StateAssertionHolds de fuel c dim b.assumes) C
        (fun rho ↦ ConditionalPost de fuel c dim given b.ensures rho ∧
          specOutcomes b de fuel c dim rho)

theorem at_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : At none b de fuel c dim C ↔ BlockAt b de fuel c dim C :=
  Iff.rfl

theorem row_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Row none b de fuel c dim C ↔ Block b de fuel c dim C :=
  Iff.rfl

theorem prepared_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) :
    Prepared none b de fuel c dim C ↔ PreparedAt b de fuel c dim C := Iff.rfl

theorem preparedColumn_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) :
    PreparedColumn none b de fuel c dim C ↔ specTriple b de fuel c dim C := Iff.rfl

theorem semantic_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) :
    Semantic none b de fuel c dim C ↔ SemanticAt b de fuel c dim C := Iff.rfl

theorem prepared_of_row {given : Band × SExpr} {b : SpecBlock} {de : DefEnv}
    {fuel : Nat} {c : Ctx} {dim : Nat} {C : BaseCom dim}
    (hinit : ∀ pre, b.assumes = some pre →
      StateAssertionHolds de fuel c dim b.assumes (PreparedState de fuel c dim pre))
    (row : At (some given) b de fuel c dim C) :
    Prepared (some given) b de fuel c dim C := by
  refine ⟨row.1, ?_⟩
  rintro rho ⟨pre, ha, rfl⟩
  exact row.2 _ (hinit pre ha)

theorem semantic_of_comOK {given : Band × SExpr} {b : SpecBlock} {de : DefEnv}
    {fuel : Nat} {c : Ctx} {dim : Nat} {C : BaseCom dim} (hwell : ComOK C)
    (hpre : ExactAssertion b.assumes) (hpost : ExactAssertion b.ensures)
    (row : Triple (fun rho ↦ ValidState rho ∧ StateAssertionHolds de fuel c dim b.assumes rho)
      C (fun rho ↦ ConditionalPost de fuel c dim given b.ensures rho ∧
        specOutcomes b de fuel c dim rho)) : Semantic (some given) b de fuel c dim C :=
  ⟨hpre, hpost, fun rho hp ↦ ⟨validState_preserved hwell rho hp.1, row rho hp⟩⟩

theorem semantic_outcomes {condition : Option (Band × SExpr)} {b : SpecBlock} {de : DefEnv}
    {fuel : Nat} {c : Ctx} {dim : Nat} {C : BaseCom dim}
    (row : Semantic condition b de fuel c dim C) :
    InvariantTriple ValidState (StateAssertionHolds de fuel c dim b.assumes) C
      (specOutcomes b de fuel c dim) := by
  cases condition with
  | none => exact SemanticAt.outcomes row
  | some given => exact fun rho hp ↦ ⟨(row.2.2 rho hp).1, (row.2.2 rho hp).2.2⟩

theorem semantic_branch {given : Band × SExpr} {b : SpecBlock} {de : DefEnv}
    {fuel : Nat} {c : Ctx} {dim : Nat} {C : BaseCom dim}
    (row : Semantic (some given) b de fuel c dim C) :
    InvariantTriple ValidState (StateAssertionHolds de fuel c dim b.assumes) C
      (ConditionalPost de fuel c dim given b.ensures) :=
  fun rho hp ↦ ⟨(row.2.2 rho hp).1, (row.2.2 rho hp).2.1⟩

#verify_clean at_none
#verify_clean row_none
#verify_clean prepared_none
#verify_clean preparedColumn_none
#verify_clean semantic_none
#verify_clean prepared_of_row
#verify_clean semantic_of_comOK
#verify_clean semantic_outcomes
#verify_clean semantic_branch

end FormalRV.QParamSpec.Hoare.RecordRows
