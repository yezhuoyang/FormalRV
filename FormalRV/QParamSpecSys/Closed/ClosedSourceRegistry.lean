import FormalRV.QParamSpecSys.CallContracts.SourceEnvironmentLayout

/-! A canonical source layout already contains the local storage and memory
proofs needed by its registry. Reconstruct only this proof index, with the same
groups/actions, so unused caller bindings can be added without replaying calls. -/
namespace FormalRV.QParamSpecSys.ClosedSourceRegistry
open FormalRV.System.SysProg Materialize SourceServices SourceEnvironmentGroups
set_option autoImplicit false

theorem append_closed {timing : SysParams} {globals : Bindings}
    {fields : List (String × Nat)} {factories : List VerifiedResources.FactoryFootprint}
    {a b : Groups timing globals (VerifiedResources.factoryDemand factories)}
    {as bs : List CallMemory.Action}
    (left : Registry timing globals fields (VerifiedResources.factoryDemand factories) a as)
    (right : Registry timing globals fields (VerifiedResources.factoryDemand factories) b bs)
    (first : registryClosed left = true) (second : registryClosed right = true) :
    registryClosed (left.append right) = true := by
  induction left with
  | nil => exact second
  | cons entry tail ih =>
      have parts := Bool.and_eq_true_iff.mp first
      exact Bool.and_eq_true_iff.mpr ⟨parts.1, ih parts.2⟩

theorem of_layout {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {factories : List VerifiedResources.FactoryFootprint}
    {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
    {groups : Groups timing globals (VerifiedResources.factoryDemand factories)}
    {actions : List CallMemory.Action}
    (saved : Layout timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active offset program groups actions) :
    ∃ registry : Registry timing globals fields (VerifiedResources.factoryDemand factories) groups actions,
      registryClosed registry = true := by
  induction saved using Layout.rec
      (motive_2 := fun _ _ _ _ _ _ _ _ groups actions _ ↦
        ∃ registry : Registry timing globals fields (VerifiedResources.factoryDemand factories) groups actions,
          registryClosed registry = true) with
  | skip => exact ⟨.nil, rfl⟩
  | nil => exact ⟨.nil, rfl⟩
  | op closed actual => exact ⟨.cons (.primitive _ _ actual) .nil, rfl⟩
  | seq _ _ first second | cons _ _ first second =>
      obtain ⟨left, leftClosed⟩ := first
      obtain ⟨right, rightClosed⟩ := second
      exact ⟨left.append right, append_closed left right leftClosed rightClosed⟩
  | loop _ _ trips => exact trips
  | @call locals active offset name args time gadget actions children group fresh found closed body
      named starts finishes exactOps contained storage memory memoryBound physicalBound returned child =>
      rcases group with ⟨⟨begin, finish, profile⟩, ops, admitted⟩
      dsimp only at starts finishes
      subst begin finish
      let group : GadgetServices.CertifiedGroup timing (envOf globals)
          (VerifiedResources.factoryDemand factories) := ⟨⟨_, _, profile⟩, ops, admitted⟩
      let entry : EntryEvidence timing globals fields (VerifiedResources.factoryDemand factories)
          group (.call (memorySummary storage memory)) :=
        .call group name actions storage memory physicalBound
      refine ⟨.cons entry .nil, ?_⟩
      change (ClosedOperationEnvironment.actionsClosed actions && true) = true
      exact Bool.and_eq_true_iff.mpr ⟨SourceEnvironmentLayout.actions_closed body, rfl⟩

/-- Keep source data unchanged and choose a closed registry proved by its layout. -/
noncomputable def block {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {factories : List VerifiedResources.FactoryFootprint}
    {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
    (saved : Block timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active offset program) :
    Block timing gadgets globals fields (VerifiedResources.factoryDemand factories) locals active offset program :=
  ⟨saved.groups, saved.actions, saved.layout, (of_layout saved.layout).choose⟩

theorem closed {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {factories : List VerifiedResources.FactoryFootprint}
    {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
    (saved : Block timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active offset program) : registryClosed (block saved).registry = true :=
  (of_layout saved.layout).choose_spec

#verify_clean append_closed
#verify_clean of_layout
#verify_clean block
#verify_clean closed
end FormalRV.QParamSpecSys.ClosedSourceRegistry
