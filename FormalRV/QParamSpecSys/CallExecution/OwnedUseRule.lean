import FormalRV.QParamSpecSys.CallLeases.CallMemoryRuleAssembly

/-! Use ready caller-owned ports without changing ownership. The rule checks an instruction's
shape and operands and preserves arbitrary lease order and historical peaks. Gate, routing,
decoder and bandwidth admission remain separate service obligations. -/
namespace FormalRV.QParamSpecSys.OwnedUseRule
open FormalRV.System.SysProg Lifetimes
open CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly
set_option autoImplicit false

theorem use_ports (timing : SysParams) (env : String → Nat) (op : SysOp)
    (ports : List Key) (time bound : Nat)
    (shape : shapeOK env op = true) (opens : allocationKeys env op = [])
    (workspace : workspaceKeys env op = []) (frees : releasedKeys env op = [])
    (owned : usedKeys env op ⊆ ports) (start : op.startAt.toNs env = time)
    (duration : 0 < opHoldNsAt timing env op.kind) :
    Rule timing env (CallMemory.events env [.primitive op]) ports ports
      time (time + opHoldNsAt timing env op.kind) bound := by
  intro before incoming healthy
  have available : (usedKeys env op).all (Lifetimes.available before.outside time) = true := by
    apply List.all_eq_true.mpr
    intro key member
    obtain ⟨lease, present, same⟩ := List.mem_map.mp (incoming.ports.mem_iff.mpr (owned member))
    apply List.any_eq_true.mpr
    exact ⟨lease, present, by simp [same, incoming.closed.ready lease present]⟩
  have holds : (match op.kind with
      | .releaseAncilla _ => true
      | _ => decide (0 < opHoldNsAt timing env op.kind)) = true := by
    split <;> first | rfl | exact decide_eq_true duration
  have valid : validStep timing env before.outside op = true := by
    simp only [validStep, shape, start, incoming.closed.clock, decide_true, opens, workspace,
      frees, List.append_nil, show unique [] = true from rfl,
      List.all_nil, available, Bool.and_self, Bool.true_and]
    exact holds
  let final := advance timing env before.outside op
  have ran : Lifetimes.run timing env [op] before.outside = some final := by
    simp only [Lifetimes.run, Lifetimes.step, valid, ↓reduceIte, Option.bind_some, final]
  have keys : final.live.map Lease.key = before.outside.live.map Lease.key := by
    simp [final, advance_live_keys, opens, workspace, frees]
  have size : final.live.length = before.outside.live.length := by
    simpa only [List.length_map] using congrArg List.length keys
  apply PrimitiveCallMemoryPorts.execute incoming healthy ran (keys ▸ incoming.ports)
  · intro lease present
    have live : final.live = before.outside.live.map (fun lease ↦
        if (usedKeys env op).contains lease.key then
          {lease with busyUntil := time + opHoldNsAt timing env op.kind} else lease) := by
      simp [final, advance, opens, workspace, frees, start]
    rw [live] at present
    obtain ⟨prior, member, rfl⟩ := List.mem_map.mp present
    split
    · exact Nat.le_refl _
    · exact (incoming.closed.ready prior member).trans (Nat.le_add_right _ _)
  · change op.startAt.toNs env ≤ _
    rw [start]
    exact Nat.le_add_right _ _
  · change max before.outside.peak final.live.length ≤ bound
    rw [size, max_eq_left healthy.1]
    exact incoming.closed.localPeak

#verify_clean use_ports
end FormalRV.QParamSpecSys.OwnedUseRule
