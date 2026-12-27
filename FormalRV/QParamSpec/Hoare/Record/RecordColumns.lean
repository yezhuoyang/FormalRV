import FormalRV.QParamSpec.Hoare.Record.RecordRows

/-!
# Classical ensures column through the selected branch

This module defines `ClassicalColumn`, which routes classical ensures conjuncts through the selected
branch. An unconditional classical column would reject a mixed recorded output whose individual
branches satisfy their authored classical assertions. The absent case stays exact
(`classicalColumn_none`); `prepared_classical`, `preparedColumn_classical` and
`column_of_guarded_prepared` derive the column from prepared rows.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning

noncomputable def ClassicalColumn (condition : Option (Band × SExpr)) (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) : Prop :=
  match condition with
  | none => specCregOf b de fuel c dim C
  | some given => underBinders de fuel b.binders c (fun cc ↦
      match b.assumes, b.ensures with
      | some pre, some post => cregHolds de fuel cc dim
          (selectedRecord de fuel cc dim given (c_eval C (PreparedState de fuel cc dim pre)))
          post.creg
      | _, _ => False)

theorem classicalColumn_none (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) :
    ClassicalColumn none b de fuel c dim C ↔ specCregOf b de fuel c dim C := Iff.rfl

theorem prepared_classical {given : Band × SExpr} {b : SpecBlock} {de : DefEnv}
    {fuel : Nat} {c : Ctx} {dim : Nat} {C : BaseCom dim}
    (row : Prepared (some given) b de fuel c dim C) :
    match b.assumes, b.ensures with
    | some pre, some post => cregHolds de fuel c dim
        (selectedRecord de fuel c dim given (c_eval C (PreparedState de fuel c dim pre)))
        post.creg
    | _, _ => False := by
  obtain ⟨pre, ha, _⟩ := row.1
  have hp := row.2 (PreparedState de fuel c dim pre) ⟨pre, ha, rfl⟩
  obtain ⟨post, he, _⟩ := hp.1
  rw [ha, he]
  simpa only [he] using! hp.2.2.2

theorem preparedColumn_classical {given : Band × SExpr} {b : SpecBlock} {de : DefEnv}
    {fuel : Nat} {c : Ctx} {dim : Nat} {C : BaseCom dim}
    (rows : PreparedColumn (some given) b de fuel c dim C) :
    ClassicalColumn (some given) b de fuel c dim C :=
  underBinders_mp1 de fuel b.binders c _ _ (fun _ h ↦ prepared_classical h) rows

theorem column_of_guarded_prepared {condition : Option (Band × SExpr)} {b : SpecBlock}
    {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat} {C : BaseCom dim}
    (hpre : b.assumes.isSome = true) (hreq : b.pre de fuel c)
    (rows : underBinders de fuel b.binders c (fun cc ↦
      SProp'.holds de fuel cc b.requires → Prepared condition b de fuel cc dim C)) :
    PreparedColumn condition b de fuel c dim C := by
  cases condition with
  | none => exact specTriple_of_guarded_prepared b de fuel c dim C hpre hreq rows
  | some given =>
      exact underBinders_mp2 de fuel b.binders c _ _ _ (fun _ hr row ↦ row hr) hreq rows

#verify_clean classicalColumn_none
#verify_clean prepared_classical
#verify_clean preparedColumn_classical
#verify_clean column_of_guarded_prepared

end FormalRV.QParamSpec.Hoare.RecordRows
