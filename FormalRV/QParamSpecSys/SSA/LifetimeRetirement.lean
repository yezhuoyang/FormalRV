import FormalRV.QParamSpecSys.Certificate.PoolRealization
import FormalRV.QParamSpecSys.SSA.WholeTraceSSA
import FormalRV.QParamSpecSys.Execution.LifetimeFrame

/-!
# Released private names stay absent

This module proves that historical SSA and successful ownership execution make a released private name
permanently absent: `step_untouched`, `run_untouched`, `live_origin`, `released_private`,
`certificate_retired` and `certificate_retired_at`. This is the structural premise needed to defer a
quantum partial trace across the remaining local operations. It includes factory workspace and every
actual touched key. No alternative lifetime checker or quantum interpretation of release is introduced.
-/

namespace FormalRV.QParamSpecSys.LifetimeRetirement

open FormalRV.System.SysProg Lifetimes PoolRealization

variable {timing : SysParams} {env : String → Nat} {key : Key}

theorem step_untouched {before after : Ledger} {op : SysOp}
    (ran : step timing env before op = some after)
    (absent : key ∉ liveKeys before)
    (unopened : key ∉ allocationKeys env op ++ workspaceKeys env op) :
    key ∉ LifetimeFrame.touched env op ∧ key ∉ liveKeys after := by
  have unused : key ∉ usedKeys env op ++ releasedKeys env op := by
    intro member
    obtain ⟨lease, live, same, _⟩ := step_owned_ready ran member
    exact absent (List.mem_toFinset.mpr (List.mem_map.mpr ⟨lease, live, same⟩))
  constructor
  · simp only [List.mem_append] at unopened unused
    simp only [LifetimeFrame.touched, LifetimeFrame.opened, List.mem_append]
    tauto
  · intro live
    rcases (step_live_iff ran key).mp live with retained | opened
    · exact absent retained.1
    · exact unopened opened

/-- An absent name cannot be used, routed, released, or implicitly reopened by the suffix. -/
theorem run_untouched {before after : Ledger} {ops : List SysOp}
    (ran : run timing env ops before = some after)
    (absent : key ∉ liveKeys before)
    (unopened : key ∉ WholeTraceSSA.allocations env ops) :
    (∀ op ∈ ops, key ∉ LifetimeFrame.touched env op) ∧ key ∉ liveKeys after := by
  induction ops generalizing before with
  | nil =>
    cases Option.some.inj ran
    exact ⟨by simp, absent⟩
  | cons op ops ih =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    have unopenedHead : key ∉ allocationKeys env op ++ workspaceKeys env op := by
      intro h
      exact unopened (List.mem_append_left _ h)
    have unopenedTail : key ∉ WholeTraceSSA.allocations env ops := by
      intro h
      exact unopened (List.mem_append_right _ h)
    obtain ⟨head, absentMiddle⟩ := step_untouched first absent unopenedHead
    obtain ⟨tail, absentFinal⟩ := ih rest absentMiddle unopenedTail
    exact ⟨by simpa only [List.mem_cons, forall_eq_or_imp] using! ⟨head, tail⟩, absentFinal⟩

/-- Every live identity comes from an explicit input or an actual prior allocation/workspace. -/
theorem live_origin {before after : Ledger} {ops : List SysOp}
    (ran : run timing env ops before = some after) (live : key ∈ liveKeys after) :
    key ∈ liveKeys before ∨ key ∈ WholeTraceSSA.allocations env ops := by
  induction ops generalizing before with
  | nil =>
    cases Option.some.inj ran
    exact Or.inl live
  | cons op ops ih =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    rcases ih rest with old | opened
    · rcases (step_live_iff first key).mp old with retained | opened
      · exact Or.inl retained.1
      · exact Or.inr (List.mem_append_left _ opened)
    · exact Or.inr (List.mem_append_right _ opened)

/-- A released private SSA name is absent from every later instruction's full footprint. -/
theorem released_private {initial final : Ledger} {front tail : List SysOp} {release : SysOp}
    (ran : run timing env (front ++ release :: tail) initial = some final)
    (ssa : WholeTraceSSA.check env (front ++ release :: tail) = true)
    (privateName : key ∉ liveKeys initial) (returned : key ∈ releasedKeys env release) :
    (∀ op ∈ tail, key ∉ LifetimeFrame.touched env op) ∧ key ∉ liveKeys final := by
  rw [run_append] at ran
  obtain ⟨before, frontRun, suffix⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨after, close, rest⟩ := Option.bind_eq_some_iff.mp suffix
  have absent := step_released_absent close returned
  obtain ⟨lease, live, same, _⟩ := step_owned_ready close (List.mem_append_right _ returned)
  have beforeLive : key ∈ liveKeys before :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨lease, live, same⟩)
  have prior : key ∈ WholeTraceSSA.allocations env front :=
    (live_origin frontRun beforeLive).resolve_left privateName
  have unique := WholeTraceSSA.all_allocations_unique ssa
  rw [WholeTraceSSA.allocations_append] at unique
  have noFuture : key ∉ WholeTraceSSA.allocations env tail := by
    intro future
    exact (List.nodup_append.mp unique).2.2 key prior key
      (List.mem_append_right _ future) rfl
  exact run_untouched rest absent noFuture

/-- Whole-program resource certificates supply the execution and the input/private separation. -/
theorem certificate_retired {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat} {body : SysProg}
    (certificate : VerifiedResources.Certificate timing env supply factories dataWidth body)
    (ssa : WholeTraceSSA.check env certificate.ops = true)
    {front tail : List SysOp} {release : SysOp}
    (partition : certificate.ops = front ++ release :: tail) (index : Nat)
    (returned : (.anc, index) ∈ releasedKeys env release) :
    (∀ op ∈ tail, (.anc, index) ∉ LifetimeFrame.touched env op) ∧
      (.anc, index) ∉ liveKeys certificate.ledger := by
  apply released_private (partition ▸ certificate.lifetime) (partition ▸ ssa) _ returned
  simp [liveKeys, initial, VerifiedResources.dataInputs]

/-- A release occurrence supplies its own prefix/suffix split; no hand-built ordering plan. -/
theorem certificate_retired_at {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat} {body : SysProg}
    (certificate : VerifiedResources.Certificate timing env supply factories dataWidth body)
    (ssa : WholeTraceSSA.check env certificate.ops = true)
    (position : Fin certificate.ops.length) (index : Nat)
    (returned : (.anc, index) ∈ releasedKeys env (certificate.ops.get position)) :
    (∀ op ∈ certificate.ops.drop (position.val + 1),
      (.anc, index) ∉ LifetimeFrame.touched env op) ∧
      (.anc, index) ∉ liveKeys certificate.ledger := by
  apply certificate_retired certificate ssa
    (front := certificate.ops.take position.val) _ index returned
  change certificate.ops = certificate.ops.take position.val ++
    certificate.ops[position.val] :: certificate.ops.drop (position.val + 1)
  rw [← List.drop_eq_getElem_cons position.isLt, List.take_append_drop]

#verify_clean step_untouched
#verify_clean run_untouched
#verify_clean live_origin
#verify_clean released_private
#verify_clean certificate_retired
#verify_clean certificate_retired_at

end FormalRV.QParamSpecSys.LifetimeRetirement
