import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemory
import FormalRV.QParamSpecSys.SSA.WholeTraceSSA

/-!
# Releasing a whole owned allocation

This module returns a complete owned allocation using linear premises (`keys_unique`, `step_all`,
`memory`). It proves the lifetime transition, including shape, distinct identities, readiness and
chronology, and avoids repeatedly searching the whole live ledger once per released key during a closed
kernel computation.
-/
namespace FormalRV.QParamSpecSys.WholeAllocationRelease
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

theorem keys_unique (keys : List Key)
    (ordered : WholeTraceSSA.ascending
      (keys.map (fun key ↦ (WholeTraceSSA.quantum key).code)) = true) : keys.Nodup := by
  apply List.Nodup.of_map (fun key ↦ (WholeTraceSSA.quantum key).code)
  have chain := (WholeTraceSSA.ascending_correct _).mp ordered
  exact (List.isChain_iff_pairwise.mp chain).imp (fun earlier ↦ Nat.ne_of_lt earlier)

theorem step_all (timing : SysParams) (env : String → Nat) (before : Ledger)
    (op : SysOp) (count : FormalRV.QEC.Parametric.IdxExpr)
    (kind : op.kind = .releaseAncilla count) (noWork : op.work = [])
    (positive : 0 < count.eval env)
    (keys : keysOf env (count.eval env) op.qubits = before.live.map Lease.key)
    (width : before.live.length = count.eval env)
    (sites : validSites env (count.eval env) op.qubits = true)
    (distinct : (before.live.map Lease.key).Nodup)
    (ready : before.live.all (fun lease ↦ decide (lease.busyUntil ≤ op.startAt.toNs env)) = true)
    (clock : before.lastStart ≤ op.startAt.toNs env) :
    step timing env before op = some ⟨[], before.peak, op.startAt.toNs env⟩ := by
  have availableKeys : (before.live.map Lease.key).all
      (available before (op.startAt.toNs env)) = true := by
    apply List.all_eq_true.mpr
    intro key member
    obtain ⟨lease, liveMember, equal⟩ := List.mem_map.mp member
    subst key
    apply List.any_eq_true.mpr
    exact ⟨lease, liveMember, by simpa using! List.all_eq_true.mp ready lease liveMember⟩
  have emptyWork : workspaceKeys env op = [] := by
    simp only [workspaceKeys, noWork, keysOf, List.flatMap_nil]
  have shape : shapeOK env op = true := by
    simp only [shapeOK, kind, noWork, keys, List.length_map, width, sites, emptyWork,
      List.isEmpty_nil, unique]
    simp [positive, distinct]
  have valid : validStep timing env before op = true := by
    simp only [validStep, shape, kind, allocationKeys, emptyWork,
      usedKeys, releasedKeys, keys, List.nil_append, List.all_nil, availableKeys, unique]
    simp [clock]
  have empty : before.live.filter (fun lease ↦
      !(keysOf env (count.eval env) op.qubits).contains lease.key) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro lease member
    have present : (before.live.map Lease.key).contains lease.key = true :=
      List.contains_iff_mem.mpr (List.mem_map_of_mem member)
    simp only [keys, present, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  simp only [step, valid, ↓reduceIte, advance, releasedKeys, kind, empty,
    allocationKeys, emptyWork, List.nil_append, List.map_nil, List.length_nil, Nat.max_zero]

/-- The whole-allocation rule also closes exactly one primitive call-memory event. -/
theorem memory (timing : SysParams) (env : String → Nat) (before : CallMemory.State)
    (op : SysOp) (count : FormalRV.QEC.Parametric.IdxExpr)
    (frames : before.frames = []) (peak : before.peak = before.outside.peak)
    (kind : op.kind = .releaseAncilla count) (noWork : op.work = [])
    (positive : 0 < count.eval env)
    (keys : keysOf env (count.eval env) op.qubits = before.outside.live.map Lease.key)
    (width : before.outside.live.length = count.eval env)
    (sites : validSites env (count.eval env) op.qubits = true)
    (ordered : WholeTraceSSA.ascending
      ((before.outside.live.map Lease.key).map (fun key ↦ (WholeTraceSSA.quantum key).code)) = true)
    (ready : before.outside.live.all
      (fun lease ↦ decide (lease.busyUntil ≤ op.startAt.toNs env)) = true)
    (clock : before.outside.lastStart ≤ op.startAt.toNs env) :
    CallMemory.run timing env [.primitive op] before =
      some (PrimitiveCallMemory.state ⟨[], before.outside.peak, op.startAt.toNs env⟩) := by
  have state : before = PrimitiveCallMemory.state before.outside := by
    cases before
    simp_all [PrimitiveCallMemory.state]
  have one := step_all timing env before.outside op count kind noWork positive keys width sites
    (keys_unique _ ordered) ready clock
  have ran : run timing env [op] before.outside =
      some ⟨[], before.outside.peak, op.startAt.toNs env⟩ := by
    simp only [run, one, Option.bind_some]
  rw [state]
  exact PrimitiveCallMemory.run ran

#verify_clean keys_unique
#verify_clean step_all
#verify_clean memory
end FormalRV.QParamSpecSys.WholeAllocationRelease
