import FormalRV.QParamSpecSys.Public.PublicProtocolContract
import FormalRV.QParamSpecSys.SSA.ProtocolSSA

/-! Public traffic coverage follows from a saved protocol run and its public final record
identities. Canonical execution retains every record identity and refuses absent reads. Thus
callers and gadget authors need no second instruction-by-instruction footprint computation. -/
namespace FormalRV.QParamSpecSys.PublicProtocolFromExecution
open FormalRV.System.SysProg Protocol PublicProtocolContract ProtocolFraming
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem reads_present {env : String → Nat} {before : State} {op : SysOp}
    (valid : recordsOK env before op = true) :
    recordKeys env op.reads ⊆ before.records.map Record.key := by
  intro key member
  have raw (t : Nat) (ready : rawReady before t key = true) :
      key ∈ before.records.map Record.key := by
    obtain ⟨record, present, good⟩ := List.any_eq_true.mp ready
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact List.mem_map.mpr ⟨record, present, good.1⟩
  have control (t : Nat) (ready : controlReady before t key = true) :
      key ∈ before.records.map Record.key := by
    obtain ⟨record, present, good⟩ := List.any_eq_true.mp ready
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact List.mem_map.mpr ⟨record, present, good.1.1⟩
  have frame (t : Nat) (ready : frameReady before t key = true) :
      key ∈ before.records.map Record.key := by
    obtain ⟨record, present, good⟩ := List.any_eq_true.mp ready
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact List.mem_map.mpr ⟨record, present, good.1.1⟩
  cases kind : op.kind <;> simp only [recordsOK, kind, Bool.and_eq_true] at valid
  all_goals first
    | exact control _ (List.all_eq_true.mp valid.2.2 key member)
    | exact raw _ (List.all_eq_true.mp valid.2.2 key member)
    | exact frame _ (List.all_eq_true.mp valid.2.2 key member)
    | simp_all only [Bool.false_eq_true, and_false, List.isEmpty_iff, List.not_mem_nil]

theorem retained {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : State} (ran : run timing env ops before = some after) :
    before.records.map Record.key ⊆ after.records.map Record.key := by
  rw [ProtocolSSA.run_keys ran]
  exact List.subset_append_left _ _

theorem traffic_retained {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : State} (ran : run timing env ops before = some after) :
    ∀ op ∈ ops, traffic env op ⊆ after.records.map Record.key := by
  induction ops generalizing before with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨next, stepped, rest⟩ := Option.bind_eq_some_iff.mp ran
    have valid := step_valid stepped
    simp only [validStep, Bool.and_eq_true] at valid
    have keys : next.records.map Record.key =
        before.records.map Record.key ++ recordKeys env head.writes := by
      rw [step_eq_advance stepped, ProtocolSSA.advance_keys timing env before head valid.1.2]
    intro op member key touched
    rcases List.mem_cons.mp member with rfl | later
    · apply retained rest
      rw [keys]
      rcases List.mem_append.mp touched with read | written
      · exact List.mem_append_left _ (reads_present valid.1.2 read)
      · exact List.mem_append_right _ written
    · exact ih rest op later touched

def close {declaration : GadgetInterfaceSpec.Declaration} {timing : SysParams}
    {env : String → Nat} {start finish : Nat} {ops : List SysOp} {after : State}
    (wellFormed : WellFormed declaration env) (noInputs : declaration.reads = [])
    (decodesExact : ((ops.flatMap (decodedBy env)).eraseDups).Perm
      (recordKeys env declaration.decodes))
    (nonempty : ops ≠ []) (saved : run timing env ops ⟨[], [], start⟩ = some after)
    (post : Return declaration env finish ⟨[], [], start⟩ after) :
    Certificate declaration timing env start finish ops :=
  ofClosedRun wellFormed noInputs
    (fun op member _ touched ↦ post.keys.mem_iff.mp
      (traffic_retained saved op member touched)) decodesExact nonempty saved post

#verify_clean reads_present
#verify_clean retained
#verify_clean traffic_retained
#verify_clean close
end FormalRV.QParamSpecSys.PublicProtocolFromExecution
