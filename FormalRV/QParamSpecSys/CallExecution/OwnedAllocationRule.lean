import FormalRV.QParamSpecSys.CallLeases.CallMemoryRuleAssembly

/-! A ready-port Hoare rule for a physical allocation request. Newly prepared
qubits remain owned across later batches; readiness includes the full reset latency.
Bandwidth admission is a separate service obligation, never inferred from ownership. -/
namespace FormalRV.QParamSpecSys.OwnedAllocationRule
open FormalRV.System.SysProg FormalRV.QEC.Parametric Lifetimes
open CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly
set_option autoImplicit false

theorem request (timing : SysParams) (env : String → Nat) (op : SysOp)
    (count : IdxExpr) (ports added : List Key) (time bound : Nat)
    (kind : op.kind = .requestAncilla count) (noWork : op.work = [])
    (positive : 0 < count.eval env) (keys : keysOf env (count.eval env) op.qubits = added)
    (width : added.length = count.eval env) (sites : validSites env (count.eval env) op.qubits = true)
    (unique : added.Nodup) (separate : List.Disjoint ports added)
    (start : op.startAt.toNs env = time)
    (duration : 0 < opHoldNsAt timing env op.kind) (room : ports.length + added.length ≤ bound) :
    Rule timing env (CallMemory.events env [.primitive op]) ports (ports ++ added)
      time (time + opHoldNsAt timing env op.kind) bound := by
  intro before incoming healthy
  have emptyWork : workspaceKeys env op = [] := by simp [workspaceKeys, noWork, keysOf]
  have opens : allocationKeys env op = added := by simp only [allocationKeys, kind, keys]
  have frees : releasedKeys env op = [] := by simp only [releasedKeys, kind]
  have uses : usedKeys env op = [] := by simp only [usedKeys, kind]
  have fresh : added.all (fun key ↦ !before.outside.live.any (fun lease ↦ lease.key == key)) = true := by
    apply List.all_eq_true.mpr
    intro key member
    suffices before.outside.live.any (fun lease ↦ lease.key == key) = false by simp [this]
    apply List.any_eq_false.mpr
    intro lease present
    intro same
    have same := beq_iff_eq.mp same
    exact List.disjoint_left.mp separate
      (incoming.ports.mem_iff.mp (List.mem_map.mpr ⟨lease, present, same⟩)) member
  have shape : shapeOK env op = true := by
    simp [shapeOK, kind, noWork, keys, width, sites, emptyWork, Lifetimes.unique, positive, unique]
  have valid : validStep timing env before.outside op = true := by
    simp [validStep, shape, start, incoming.closed.clock, opens, emptyWork,
      uses, frees, Lifetimes.unique, unique, fresh, kind]
    simpa only [← kind] using duration
  let final := advance timing env before.outside op
  have saved : Lifetimes.run timing env [op] before.outside = some final := by
    simp only [Lifetimes.run, Lifetimes.step, valid, ↓reduceIte, Option.bind_some, final]
  have live : final.live = before.outside.live ++ added.map (fun key ↦ ⟨key, time + opHoldNsAt timing env op.kind⟩) := by
    simp [final, advance, uses, frees, opens, emptyWork, start]
  have finalKeys : (final.live.map Lease.key).Perm (ports ++ added) := by
    rw [live, List.map_append]
    simpa only [List.map_map, Function.comp_def, List.map_id'] using incoming.ports.append_right added
  have size : before.outside.live.length = ports.length := by
    simpa only [List.length_map] using incoming.ports.length_eq
  apply PrimitiveCallMemoryPorts.execute incoming healthy saved finalKeys
  · intro lease present
    rw [live] at present
    rcases List.mem_append.mp present with old | new
    · exact (incoming.closed.ready lease old).trans (Nat.le_add_right _ _)
    · obtain ⟨key, _, rfl⟩ := List.mem_map.mp new
      exact Nat.le_refl _
  · change op.startAt.toNs env ≤ _
    rw [start]
    exact Nat.le_add_right _ _
  · change max before.outside.peak final.live.length ≤ bound
    rw [live, List.length_append, List.length_map, size]
    exact max_le incoming.closed.localPeak room

#verify_clean request
end FormalRV.QParamSpecSys.OwnedAllocationRule
