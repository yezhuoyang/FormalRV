import FormalRV.QParamSpecSys.Materialize.Materialize

/-! Every finite declarative source expansion is executable with sufficient traversal fuel.
This lets admission reuse a saved source proof instead of replaying its entire recursive
materializer. Fuel limits proof traversal only; all operations, parameters and times remain
exactly those of the original interpreter. Runtime guards still have no Expands constructor. -/
namespace FormalRV.QParamSpecSys.MaterializeCompleteness
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

theorem eventually {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {ops : List SysOp}
    (source : Expands gadgets globals locals active offset program ops) :
    ∃ bound, ∀ fuel, bound ≤ fuel →
      expand gadgets globals fuel locals active offset program = some ops := by
  induction source using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices ops _ ↦
        ∃ bound, ∀ fuel, bound ≤ fuel → collect
          (fun j ↦ expand gadgets globals fuel ((binder, first + j) :: locals)
            active (offset + j * step) body) indices = some ops) with
  | skip =>
      refine ⟨1, ?_⟩
      intro fuel enough
      cases fuel with
      | zero => omega
      | succ fuel => rfl
  | op closed =>
      refine ⟨1, ?_⟩
      intro fuel enough
      cases fuel with
      | zero => omega
      | succ fuel => simp only [expand, closed, ↓reduceIte]
  | seq _ _ first second =>
      obtain ⟨left, first⟩ := first
      obtain ⟨right, second⟩ := second
      refine ⟨max left right + 1, ?_⟩
      intro fuel enough
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [expand, first fuel (by omega), second fuel (by omega)]
  | loop closed _ trips =>
      obtain ⟨bound, trips⟩ := trips
      refine ⟨bound + 1, ?_⟩
      intro fuel enough
      cases fuel with
      | zero => omega
      | succ fuel => simpa only [expand, closed, ↓reduceIte] using trips fuel (by omega)
  | call fresh found closed _ body =>
      obtain ⟨bound, body⟩ := body
      refine ⟨bound + 1, ?_⟩
      intro fuel enough
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [expand, fresh, found, Bool.false_eq_true, ↓reduceIte]
          dsimp only [Bind.bind, Option.bind]
          simpa only [closed, ↓reduceIte] using (body fuel (by omega))
  | nil => exact ⟨0, fun _ _ ↦ rfl⟩
  | cons _ _ first second =>
      obtain ⟨left, first⟩ := first
      obtain ⟨right, second⟩ := second
      refine ⟨max left right, ?_⟩
      intro fuel enough
      simp [collect, first fuel (by omega), second fuel (by omega)]

theorem executable {gadgets : List SysGadget} {globals : Bindings}
    {program : SysProg} {ops : List SysOp}
    (source : Expands gadgets globals [] [] 0 program ops)
    (declarations : declarationsOK globals gadgets = true) :
    ∃ fuel, materialize fuel globals gadgets program = some ops := by
  obtain ⟨bound, accepted⟩ := eventually source
  exact ⟨bound, by simpa only [materialize, declarations, ↓reduceIte] using
    (accepted bound (Nat.le_refl bound))⟩

#verify_clean eventually
#verify_clean executable
end FormalRV.QParamSpecSys.MaterializeCompleteness
