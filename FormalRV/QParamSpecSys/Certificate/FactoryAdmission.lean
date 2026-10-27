import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-!
# Factory admission boundaries

This module proves the factory admission boundaries shared with native request lowering:
`insufficient_hold_refused`, `wrong_output_refused`, `zero_workspace_refused` and
`insufficient_workspace_refused`. These are resource checks on the certificate, not factory fidelity or
fault-tolerance assumptions.
-/

namespace FormalRV.QParamSpecSys.FactoryAdmission

open FormalRV.System.SysProg VerifiedResources

/-- A request cannot use the machine's hold to undercut its selected factory contract. -/
theorem insufficient_hold_refused {timing : SysParams} {env : String → Nat}
    {factories : List FactoryFootprint} {op : SysOp} {state : Nat}
    {factory : FactoryFootprint} (kind : op.kind = .requestMagic state)
    (lookup : factoryFor factories state = some factory)
    (short : opHoldNsAt timing env op.kind < factory.minimumLatencyNs) :
    factoryFits timing env factories op = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨actual, found, _, _, _, fits, _, _⟩ := factoryFits_contract kind accepted
  have same : actual = factory := Option.some.inj (found.symm.trans lookup)
  subst actual
  exact (Nat.not_le_of_gt short) fits

#verify_clean insufficient_hold_refused

/-- A factory contract must describe the complete encoded output of this request. -/
theorem wrong_output_refused {timing : SysParams} {env : String → Nat}
    {factories : List FactoryFootprint} {op : SysOp} {state : Nat}
    {factory : FactoryFootprint} (kind : op.kind = .requestMagic state)
    (lookup : factoryFor factories state = some factory)
    (wrong : (Lifetimes.keysOf env 1 op.qubits).length ≠ factory.outputQubits) :
    factoryFits timing env factories op = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨actual, found, _, _, _, _, width, _⟩ := factoryFits_contract kind accepted
  have same : actual = factory := Option.some.inj (found.symm.trans lookup)
  subst actual
  exact wrong width

/-- The existing resource model requires a positive factory workspace reservation. -/
theorem zero_workspace_refused {timing : SysParams} {env : String → Nat}
    {factories : List FactoryFootprint} {op : SysOp} {state : Nat}
    {factory : FactoryFootprint} (kind : op.kind = .requestMagic state)
    (lookup : factoryFor factories state = some factory) (zero : factory.workspaceQubits = 0) :
    factoryFits timing env factories op = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨actual, found, _, positive, _⟩ := factoryFits_contract kind accepted
  have same : actual = factory := Option.some.inj (found.symm.trans lookup)
  subst actual
  simp [zero] at positive

/-- A declared workspace cannot be under-allocated by the emitted system instruction. -/
theorem insufficient_workspace_refused {timing : SysParams} {env : String → Nat}
    {factories : List FactoryFootprint} {op : SysOp} {state : Nat}
    {factory : FactoryFootprint} (kind : op.kind = .requestMagic state)
    (lookup : factoryFor factories state = some factory)
    (short : (Lifetimes.workspaceKeys env op).length < factory.workspaceQubits) :
    factoryFits timing env factories op = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨actual, found, _, _, _, _, _, fits⟩ := factoryFits_contract kind accepted
  have same : actual = factory := Option.some.inj (found.symm.trans lookup)
  subst actual
  exact (Nat.not_le_of_gt short) fits

#verify_clean wrong_output_refused
#verify_clean zero_workspace_refused
#verify_clean insufficient_workspace_refused

end FormalRV.QParamSpecSys.FactoryAdmission
