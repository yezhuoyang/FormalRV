import FormalRV.QParamSpecSys.SourceAssembly.ExpansionUniqueness
import FormalRV.QParamSpecSys.CallContracts.CallContractAssembly

/-! Reuse complete composite contracts across caller stacks after argument resolution.
Uniqueness follows from source derivations and deterministic local runs, not from evaluating
the expanded program. Alternative service envelopes still require their own admission proof.
-/
namespace FormalRV.QParamSpecSys.SourceServices
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize GadgetServices
set_option autoImplicit false

theorem memorySummary_unique {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {leftOps rightOps : List SysOp} {leftActions rightActions : List CallMemory.Action}
    (left : CallLifetimeContract.Certificate timing env fields name start finish leftOps)
    (leftMemory : CallMemory.Certificate timing env leftActions (localInputs env leftOps))
    (right : CallLifetimeContract.Certificate timing env fields name start finish rightOps)
    (rightMemory : CallMemory.Certificate timing env rightActions (localInputs env rightOps))
    (ops : leftOps = rightOps) (actions : leftActions = rightActions) :
    memorySummary left leftMemory = memorySummary right rightMemory := by
  cases ops
  cases actions
  have ledger := Option.some.inj (left.lifetime.symm.trans right.lifetime)
  have memory := Option.some.inj (leftMemory.executed.symm.trans rightMemory.executed)
  simp only [memorySummary, ledger, memory]

theorem Layout.actions_unique {timing : SysParams} {gadgets : List SysGadget}
    {globals locals : Bindings} {fields : List (String × Nat)}
    {extra : MachineContract.Axis → SysOp → Nat} {active : List String} {offset : Nat}
    {program : SysProg} {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (left :
      Layout timing gadgets globals fields extra locals active offset program groups actions) :
    ∀ {otherActive otherGroups otherActions},
      Layout timing gadgets globals fields extra locals otherActive offset program
        otherGroups otherActions → actions = otherActions := by
  induction left using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups actions _ ↦
        ∀ {otherActive otherGroups otherActions},
          Trips timing gadgets globals fields extra locals otherActive offset binder first step
            body indices otherGroups otherActions → actions = otherActions) with
  | skip => intro _ _ _ right; cases right; rfl
  | op closed actual => intro _ _ _ right; cases right; rfl
  | seq first second ih₁ ih₂ =>
      intro _ _ _ right
      cases right with
      | seq a b => rw [ih₁ a, ih₂ b]
  | loop closed trips ih =>
      intro _ _ _ right
      cases right with
      | loop _ other => exact ih other
  | call fresh found closed body named start finish exactOps admitted storage memory
      memoryBound physicalBound returned ih =>
      intro _ _ _ right
      cases right with
      | call fresh' found' closed' body' named' start' finish' exactOps' admitted' storage'
          memory' memoryBound' physicalBound' returned' =>
          have same := Option.some.inj (found.symm.trans found')
          subst same
          have ops := exactOps.trans ((body.expands.unique body'.expands).trans exactOps'.symm)
          exact congrArg (fun summary ↦ [CallMemory.Action.call summary])
            (memorySummary_unique storage memory storage' memory' ops (ih body'))
  | nil => rename_i _ _ _ right; cases right; rfl
  | cons first rest ih₁ ih₂ =>
      rename_i _ _ _ right
      cases right with
      | cons a b => rw [ih₁ a, ih₂ b]

/-- The caller supplies its source derivation, not a new physical or opaque execution proof. -/
def Block.reuseLocal {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {fromActive toActive : List String} {offset finish : Nat} {program : SysProg} {name : String}
    (source : Block timing gadgets globals fields extra locals fromActive offset program)
    (target : Block timing gadgets globals fields extra locals toActive offset program)
    (proof : CallContractAssembly.LocalProof timing (envOf globals) fields name offset finish
      (source.groups.flatMap CertifiedGroup.ops) source.actions) :
    CallContractAssembly.LocalProof timing (envOf globals) fields name offset finish
      (target.groups.flatMap CertifiedGroup.ops) target.actions := by
  rw [← source.layout.expands.unique target.layout.expands,
    ← source.layout.actions_unique target.layout]
  exact proof

#verify_clean memorySummary_unique
#verify_clean Layout.actions_unique
#verify_clean Block.reuseLocal
end FormalRV.QParamSpecSys.SourceServices
