import FormalRV.QParamSpecSys.CallMemory.WholeAllocationRelease
import FormalRV.QParamSpecSys.CallLeases.CallMemoryRuleAssembly

/-! Release all owned caller ports after an opaque phase. The rule accepts arbitrary
lease order and preserves both historical peaks, including private callee workspace. -/
namespace FormalRV.QParamSpecSys.OwnedReleaseRule
open FormalRV.System.SysProg FormalRV.QEC.Parametric Lifetimes
open CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly
set_option autoImplicit false

theorem release_all (timing : SysParams) (env : String → Nat) (op : SysOp)
    (count : IdxExpr) (ports : List Key) (time bound : Nat)
    (kind : op.kind = .releaseAncilla count) (noWork : op.work = [])
    (positive : 0 < count.eval env) (keys : keysOf env (count.eval env) op.qubits = ports)
    (width : ports.length = count.eval env) (sites : validSites env (count.eval env) op.qubits = true)
    (unique : ports.Nodup) (start : op.startAt.toNs env = time) :
    Rule timing env (CallMemory.events env [.primitive op]) ports [] time time bound := by
  have localRule : CallMemoryRules.Triple timing env [.primitive op]
      (CallMemoryClosedFamily.Closed ports time bound) (CallMemoryClosedFamily.Closed [] time bound) := by
    intro before incoming
    have step := WholeAllocationRelease.step_all timing env before.outside op count kind noWork positive
      (keys.trans incoming.keys.symm)
      (by have size := congrArg List.length incoming.keys; simpa only [List.length_map, width] using size)
      sites (incoming.keys ▸ unique)
      (by apply List.all_eq_true.mpr; intro lease member; exact decide_eq_true (start ▸ incoming.ready lease member))
      (by rw [start]; exact incoming.clock)
    let after : CallMemory.State := ⟨⟨[], before.outside.peak, time⟩, [], before.peak⟩
    refine ⟨after, ?_, rfl, rfl, by simp [after], by simp [after], incoming.localPeak, incoming.peak⟩
    simp only [CallMemory.run, CallMemory.step, CallMemory.transition, CallMemory.unprotected,
      incoming.frames, List.all_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      step, bind, pure, Option.bind, CallMemory.demand, List.length_nil, List.map_nil,
      List.sum_nil, Nat.zero_add, Nat.max_zero, start, after]
  intro before incoming healthy
  obtain ⟨after, ran, ready⟩ := CallMemoryPortTransport.triple localRule before incoming
  have exactEvents : CallMemory.events env [.primitive op] = [.primitive op] := by rfl
  refine ⟨after, ?_, ready, run_coherent healthy ran⟩
  rw [exactEvents]
  exact ran

#verify_clean release_all
end FormalRV.QParamSpecSys.OwnedReleaseRule
