import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceAssembly
import FormalRV.QParamSpecSys.SourceChecks.OwnershipAssembly

/-! Reuse a saved primitive source expansion for ownership. Primitive conflicts remain
obligations of physical admission. Calls are excluded from this rule, so wrapping a primitive
callee still preserves the separate whole-call exclusion check at its caller. -/
namespace FormalRV.QParamSpecSys.PrimitiveSourceOwnership
open FormalRV.System.SysProg Materialize SourceOwnership OwnershipAssembly
set_option autoImplicit false

theorem expose {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {ops : List SysOp}
    (source : Expands gadgets globals locals active offset program ops) :
    PrimitiveSourceAssembly.noCalls program = true →
    ∃ regions, Exposes timing gadgets globals locals active offset program regions ∧
      PrimitiveRegions regions := by
  induction source using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices _ _ ↦
        PrimitiveSourceAssembly.noCalls body = true →
        ∃ blocks : List (Nat × List Region), blocks.map Prod.fst = indices ∧
          ExposedTrips timing gadgets globals locals active offset binder first step body blocks ∧
          PrimitiveRegions (blocks.flatMap Prod.snd)) with
  | skip => exact fun _ ↦ ⟨[], .skip, rfl⟩
  | op => exact fun _ ↦ ⟨_, .op, rfl⟩
  | seq _ _ first second =>
      intro plain
      have parts := Bool.and_eq_true_iff.mp plain
      obtain ⟨left, exposedLeft, primitiveLeft⟩ := first parts.1
      obtain ⟨right, exposedRight, primitiveRight⟩ := second parts.2
      exact ⟨left ++ right, .seq exposedLeft exposedRight,
        primitive_append left right primitiveLeft primitiveRight⟩
  | loop _ _ trips =>
      intro plain
      obtain ⟨blocks, indices, exposed, primitive⟩ := trips plain
      exact ⟨blocks.flatMap Prod.snd, .loop indices exposed, primitive⟩
  | call => intro plain; contradiction
  | nil => exact ⟨[], rfl, by simp [ExposedTrips], rfl⟩
  | @cons locals active offset binder firstIndex step body j js head tail _ _ first second =>
      rename_i plain
      obtain ⟨regions, exposed, primitive⟩ := first plain
      obtain ⟨blocks, indices, rest, remaining⟩ := second plain
      refine ⟨(j, regions) :: blocks, ?_, ?_, ?_⟩
      · simpa only [List.map_cons] using congrArg (_ :: ·) indices
      · exact exposed_cons _ _ _ _ _ _ _ _ _ _ _ _ _ exposed rest
      · exact primitive_append regions _ primitive remaining

theorem safe {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {ops : List SysOp}
    (source : Expands gadgets globals locals active offset program ops)
    (plain : PrimitiveSourceAssembly.noCalls program = true) :
    ∃ regions, Exposes timing gadgets globals locals active offset program regions ∧ Safe regions := by
  obtain ⟨regions, exposed, primitive⟩ := expose source plain
  exact ⟨regions, exposed, safe_primitives primitive⟩

theorem call_exposed {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {name : String}
    {args : List FormalRV.QEC.Parametric.IdxExpr} {time : Time}
    {gadget : SysGadget} {ops : List SysOp}
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (expanded : Expands gadgets globals locals active offset (.call name args time) ops)
    (plain : PrimitiveSourceAssembly.noCalls gadget.body = true) :
    Exposes timing gadgets globals locals active offset (.call name args time)
      [callRegion globals locals offset time gadget args ops] := by
  cases expanded with
  | @call _ _ _ _ _ _ actual _ fresh selected closed source =>
      have same : gadget = actual := Option.some.inj (found.symm.trans selected)
      subst actual
      obtain ⟨regions, exposed, valid⟩ := safe (timing := timing) source plain
      exact .call found (.call fresh found closed source) exposed valid

#verify_clean expose
#verify_clean safe
#verify_clean call_exposed
end FormalRV.QParamSpecSys.PrimitiveSourceOwnership
