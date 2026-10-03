import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25RegisterFamily
import FormalRV.QParamSpecSys.ProtocolHistory

/-! Enter the complete saved extraction/decoder component from arbitrary caller history.
Only a fresh syndrome interval and the entry clock are checked at a caller. All old records
remain, and arbitrary old routes are invalidated solely by the actual component instructions.
Physical ownership and source-level call reservations are separate mandatory obligations. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25ProtocolHistory
open FormalRV.System.SysProg FormalRV.QParamSpecSys Protocol ProtocolFraming
open Surface25Completion Surface25ServiceBounds Surface25RegisterFamily
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def scheduledOps (quantum : Reg → Nat) (classical : CReg → Nat) (epoch : Nat) :=
  (relocated quantum classical).map (ClockTranslation.operation program.env epoch)

theorem traffic_bound : ∀ op ∈ Surface25Trace.ops, ∀ key ∈ traffic program.env op,
    key.1 = .syndrome ∧ key.2 < 624 := by decide +kernel

theorem separate_disjoint_history (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) (foreign : State)
    (fresh : ∀ record ∈ foreign.records, record.key.1 = .syndrome →
      record.key.2 < classical .syndrome ∨ classical .syndrome + 624 ≤ record.key.2) :
    ∀ op ∈ scheduledOps quantum classical epoch,
      ProtocolHistory.RecordsSeparate program.env foreign op := by
  intro op member record present touched
  change op ∈ (relocated quantum classical).map
    (ClockTranslation.operation program.env epoch) at member
  obtain ⟨moved, inMoved, movedEq⟩ := List.mem_map.mp member
  subst op
  change moved ∈ Surface25Trace.ops.map
    (RegisterOffset.operation program.env quantum classical) at inMoved
  obtain ⟨source, inSource, sourceEq⟩ := List.mem_map.mp inMoved
  subst moved
  have projected : traffic program.env (ClockTranslation.operation program.env epoch
      (RegisterOffset.operation program.env quantum classical source)) =
      (traffic program.env source).map
        (RegisterOffset.frameRenaming quantum classical).classical := by
    simp only [traffic, ClockTranslation.operation, RegisterOffset.operation,
      RegisterOffset.record_keys program.env quantum classical, List.map_append]
  rw [projected] at touched
  obtain ⟨key, inside, equal⟩ := List.mem_map.mp touched
  have species : record.key.1 = key.1 := (congrArg Prod.fst equal).symm
  have index : record.key.2 = key.2 + classical key.1 := (congrArg Prod.snd equal).symm
  have sourceBounds := traffic_bound source inSource key inside
  have sourceReg := sourceBounds.1
  have old := fresh record present (species.trans sourceReg)
  rw [index, sourceReg] at old
  omega

theorem separate_history (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) (foreign : State)
    (fresh : ∀ record ∈ foreign.records, record.key.1 = .syndrome →
      record.key.2 < classical .syndrome) :
    ∀ op ∈ scheduledOps quantum classical epoch,
      ProtocolHistory.RecordsSeparate program.env foreign op :=
  separate_disjoint_history quantum classical epoch foreign
    (fun record member reg ↦ Or.inl (fresh record member reg))

theorem nonempty (quantum : Reg → Nat) (classical : CReg → Nat) (epoch : Nat) :
    scheduledOps quantum classical epoch ≠ [] := by
  simp only [scheduledOps, relocated, ne_eq, List.map_eq_nil_iff]
  decide +kernel

def output (quantum : Reg → Nat) (classical : CReg → Nat) (epoch : Nat) (foreign : State) :=
  framed (ProtocolHistory.retained program.env (scheduledOps quantum classical epoch) foreign)
    (scheduledExecution quantum classical epoch).protocolAfter

theorem enter_disjoint (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) (foreign : State)
    (fresh : ∀ record ∈ foreign.records, record.key.1 = .syndrome →
      record.key.2 < classical .syndrome ∨ classical .syndrome + 624 ≤ record.key.2)
    (clock : foreign.lastStart ≤ epoch) :
    Protocol.run timing program.env (scheduledOps quantum classical epoch) foreign =
      some (output quantum classical epoch foreign) :=
  ProtocolHistory.run_empty_entry
    (scheduledExecution quantum classical epoch).protocol
    (separate_disjoint_history quantum classical epoch foreign fresh)
    (nonempty quantum classical epoch)
    (by simpa only [IdentityTransport.protocol, Protocol.initial, Nat.zero_add] using clock)

theorem enter (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) (foreign : State)
    (fresh : ∀ record ∈ foreign.records, record.key.1 = .syndrome →
      record.key.2 < classical .syndrome)
    (clock : foreign.lastStart ≤ epoch) :
    Protocol.run timing program.env (scheduledOps quantum classical epoch) foreign =
      some (output quantum classical epoch foreign) :=
  ProtocolHistory.run_empty_entry
    (scheduledExecution quantum classical epoch).protocol
    (separate_history quantum classical epoch foreign fresh)
    (nonempty quantum classical epoch)
    (by simpa only [IdentityTransport.protocol, Protocol.initial, Nat.zero_add] using clock)

theorem completeness (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) (foreign : State) :
    Protocol.complete (output quantum classical epoch foreign) = Protocol.complete foreign := by
  unfold output
  rw [ProtocolHistory.complete_history, local_complete, Bool.and_true]

theorem record_count (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) (foreign : State) :
    (output quantum classical epoch foreign).records.length = foreign.records.length + 624 := by
  change (foreign.records ++ ((Surface25Protocol.execution.final.records.map _).map _)).length = _
  rw [List.length_append, List.length_map, List.length_map, Surface25Protocol.decoded_records.1]

#verify_clean traffic_bound
#verify_clean separate_disjoint_history
#verify_clean separate_history
#verify_clean nonempty
#verify_clean enter
#verify_clean enter_disjoint
#verify_clean completeness
#verify_clean record_count
end FormalRV.Audit.SystemPaperInputs.Surface25ProtocolHistory
