import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionReturn

/-! Supported, admitted physical instructions may allocate and release only ancilla identities.
The proof uses the existing shape and execution checks, including the workspace restriction;
instruction support alone is insufficient to justify an arbitrary workspace operand. -/
namespace FormalRV.QParamSpecSys.PhysicalDataPreservation
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

theorem keys_register {env : String → Nat} {fallback : Nat} {sites : List Site}
    {reg : Reg} (typed : sites.all (fun site ↦ site.reg == reg) = true)
    {key : Key} (member : key ∈ keysOf env fallback sites) : key.1 = reg := by
  obtain ⟨site, present, belongs⟩ := List.mem_flatMap.mp member
  obtain ⟨index, _, same⟩ := List.mem_map.mp belongs
  have named := of_decide_eq_true (List.all_eq_true.mp typed site present)
  exact (congrArg Prod.fst same).symm.trans named

theorem private_step {env : String → Nat} {op : SysOp}
    (supported : VerifiedResources.supported env op = true) (shape : shapeOK env op = true) :
    LifetimeSelectionReturn.privateData env op = true := by
  have workspace : op.work.all (fun site ↦ site.reg == .anc) = true := by
    cases kind : op.kind <;>
      simp only [VerifiedResources.supported, kind, Bool.and_eq_true] at supported <;>
      simp only [shapeOK, kind, Bool.and_eq_true] at shape
    all_goals first
      | exact supported.1.2.2
      | have empty : op.work = [] := List.isEmpty_iff.mp shape.1.1.2
        simp [empty]
  apply List.all_eq_true.mpr
  intro key member
  have typed : key.1 = .anc := by
    simp only [List.mem_append] at member
    rcases member with (released | allocated) | work
    · cases kind : op.kind <;> simp only [releasedKeys, kind, List.not_mem_nil] at released
      rename_i count
      have sites : op.qubits.all (fun site ↦ site.reg == .anc) = true := by
        simp only [VerifiedResources.supported, kind, Bool.and_eq_true] at supported
        exact supported.1.2
      exact keys_register sites released
    · cases kind : op.kind <;> simp only [allocationKeys, kind, List.not_mem_nil] at allocated
      rename_i count
      have sites : op.qubits.all (fun site ↦ site.reg == .anc) = true := by
        simp only [VerifiedResources.supported, kind, Bool.and_eq_true] at supported
        exact supported.1.2
      exact keys_register sites allocated
    · exact keys_register workspace work
  simp [typed]

theorem run_private {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Ledger} (ran : run timing env ops before = some after)
    (supported : ops.all (VerifiedResources.supported env) = true) :
    ops.all (LifetimeSelectionReturn.privateData env) = true := by
  induction ops generalizing before with
  | nil => rfl
  | cons op rest ih =>
      cases stepped : step timing env before op with
      | none => simp [run, stepped] at ran
      | some next =>
          have tail : run timing env rest next = some after := by
            simpa only [run, stepped, Option.bind_some] using ran
          have valid := step_valid stepped
          have shape : shapeOK env op = true := by
            simp only [validStep, Bool.and_eq_true] at valid
            exact valid.1.1.1.1.1
          simp only [List.all_cons, Bool.and_eq_true] at supported ⊢
          exact ⟨private_step supported.1 shape, ih tail supported.2⟩

#verify_clean keys_register
#verify_clean private_step
#verify_clean run_private
end FormalRV.QParamSpecSys.PhysicalDataPreservation
