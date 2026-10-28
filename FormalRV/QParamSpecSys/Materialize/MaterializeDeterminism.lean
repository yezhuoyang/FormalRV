import FormalRV.QParamSpecSys.Materialize.Materialize

/-!
# Determinism of source expansion

This module proves that source expansion has one exact primitive trace: `Expands.unique` and
`expands_unique` show that independent certified traversals agree.
-/
namespace FormalRV.QParamSpecSys.Materialize
open FormalRV.System.SysProg
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem Expands.unique {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {ops : List SysOp}
    (left : Expands gadgets globals locals active offset program ops) :
    ∀ {otherActive other}, Expands gadgets globals locals otherActive offset program other →
      ops = other := by
  induction left using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices ops _ ↦
        ∀ {otherActive other}, Trips gadgets globals locals otherActive offset binder first
          step body indices other → ops = other) with
  | skip => intro _ _ right; cases right; rfl
  | op closed => intro _ _ right; cases right; rfl
  | seq first second ih₁ ih₂ =>
      intro _ _ right
      cases right with
      | seq a b => rw [ih₁ a, ih₂ b]
  | loop closed trips ih =>
      intro _ _ right
      cases right with
      | loop _ other => exact ih other
  | call fresh found closed body ih =>
      intro _ _ right
      cases right with
      | call _ found' _ body' =>
          have same := Option.some.inj (found.symm.trans found')
          subst same
          exact ih body'
  | nil => rename_i _ _ right; cases right; rfl
  | cons first rest ih₁ ih₂ =>
      rename_i _ _ right
      cases right with
      | cons a b => rw [ih₁ a, ih₂ b]

theorem expands_unique {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {left right : List SysOp}
    (first : Expands gadgets globals locals active offset program left)
    (second : Expands gadgets globals locals active offset program right) : left = right := by
  exact Expands.unique first second

#verify_clean Expands.unique
#verify_clean expands_unique
end FormalRV.QParamSpecSys.Materialize
