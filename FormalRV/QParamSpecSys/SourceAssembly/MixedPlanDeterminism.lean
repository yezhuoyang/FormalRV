import FormalRV.QParamSpecSys.SourceAssembly.MixedSourcePlan

/-! The indexed source determines the full nested plan, including empty calls and loop scopes.
Agreement of erased physical traces alone would not establish this stronger property.
-/
namespace FormalRV.QParamSpecSys.MixedSourcePlan
open FormalRV.System.SysProg Materialize
set_option autoImplicit false

theorem layout_unique {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {left right : Tree}
    (first : Layout gadgets globals locals active offset program left)
    (second : Layout gadgets globals locals active offset program right) : left = right := by
  induction first using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices left _ ↦
        ∀ right, Trips gadgets globals locals active offset binder first step body indices right →
          left = right) generalizing right with
  | skip => cases second; rfl
  | op closed => cases second; rfl
  | seq a b ia ib =>
    cases second with
    | seq c d => exact congrArg₂ Tree.sequence (ia c) (ib d)
  | loop closed trips ih =>
    cases second with
    | loop other rest => exact ih _ rest
  | call fresh found closed spanClosed body ih =>
    cases second with
    | call otherFresh otherFound otherClosed otherSpan otherBody =>
      have same := Option.some.inj (found.symm.trans otherFound)
      cases same
      exact congrArg (Tree.invoke _ _ _) (ih otherBody)
  | nil => rename_i right other; cases other; rfl
  | cons head tail ih it =>
    rename_i right other
    cases other with
    | cons other rest => exact congrArg₂ Tree.sequence (ih other) (it _ rest)

#verify_clean layout_unique
end FormalRV.QParamSpecSys.MixedSourcePlan
