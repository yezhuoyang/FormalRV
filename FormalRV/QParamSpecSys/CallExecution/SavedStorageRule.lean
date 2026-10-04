import FormalRV.QParamSpecSys.CallExecution.SavedPrimitiveRule
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemoryConverse

/-! A storage contract supplies a physical caller rule without replaying its body.
The interface includes every borrowed port and every retained private output.
Canonical primitive execution is equivalent to physical lifetime execution; opaque
call events cannot be erased by this rule. -/
namespace FormalRV.QParamSpecSys.SavedStorageRule
open FormalRV.System.SysProg Lifetimes CallLifetimeContract
open CallMemoryRuleAssembly PrimitiveCallMemoryPorts
set_option autoImplicit false

/-- Prove the list equation abstractly, before any large gadget body is substituted. -/
theorem iteration_actions (body : Nat → List SysOp) (count : Nat) :
    CallMemoryIterations.actions (fun i ↦ (body i).map CallMemory.Action.primitive) count =
      ((List.range count).flatMap body).map CallMemory.Action.primitive := by
  simp only [CallMemoryIterations.actions, List.map_flatMap]

theorem clock_bound {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Ledger} {finish : Nat}
    (ran : Lifetimes.run timing env ops before = some after)
    (incoming : before.lastStart ≤ finish)
    (ends : ∀ op ∈ ops, op.startAt.toNs env ≤ finish) : after.lastStart ≤ finish := by
  induction ops generalizing before with
  | nil => cases Option.some.inj ran; exact incoming
  | cons op rest ih =>
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp ran
      apply ih tail
      · rw [LifetimePassiveSuffix.step_clock first]
        exact ends op (List.mem_cons_self ..)
      · intro item member
        exact ends item (List.mem_cons_of_mem _ member)

theorem rule {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {entry finish bound : Nat}
    {ops : List SysOp}
    (storage : Certificate timing env fields name entry finish ops)
    (peak : storage.ledger.peak ≤ bound) :
    Rule timing env (CallMemory.events env (ops.map CallMemory.Action.primitive))
      (borrowed env (ordered env ops))
      (borrowed env (ordered env ops) ++
        (retained (borrowed env (ordered env ops)) storage.ledger).map Lease.key)
      entry finish bound := by
  have ports := CallMemoryRefinement.borrowed_partition _ storage.ledger
    (of_decide_eq_true storage.inputsUnique)
    (Lifetimes.run_unique (Lifetimes.initial_unique _ storage.inputsUnique) storage.lifetime)
    (by intro key member
        obtain ⟨lease, present, same⟩ := storage.borrowed_present member
        exact List.mem_map.mpr ⟨lease, present, same⟩)
  have clock : storage.ledger.lastStart ≤ finish :=
    clock_bound storage.lifetime (Nat.zero_le _) (by
      intro op member
      have window := of_decide_eq_true (List.all_eq_true.mp storage.windows op member)
      exact (Nat.le_add_right _ _).trans window.2)
  have saved := SavedPrimitiveRule.of_run storage.lifetime ports
    (fun _ member ↦ storage.returned_ready member) clock peak storage.interval
    storage.starts_after_entry
  rw [PrimitiveCallMemoryPorts.events storage.lifetime] at saved
  rw [PrimitiveCallMemory.events_primitives]
  exact saved

/-- Closed workspace is discharged once by the gadget, leaving exactly its borrowed ports. -/
theorem closed {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {entry finish bound : Nat}
    {ops : List SysOp}
    (storage : Certificate timing env fields name entry finish ops)
    (peak : storage.ledger.peak ≤ bound)
    (released : retained (borrowed env (ordered env ops)) storage.ledger = []) :
    Rule timing env (CallMemory.events env (ops.map CallMemory.Action.primitive))
      (borrowed env (ordered env ops)) (borrowed env (ordered env ops))
      entry finish bound := by
  simpa only [released, List.map_nil, List.append_nil] using rule storage peak

#verify_clean clock_bound
#verify_clean iteration_actions
#verify_clean rule
#verify_clean closed
end FormalRV.QParamSpecSys.SavedStorageRule
