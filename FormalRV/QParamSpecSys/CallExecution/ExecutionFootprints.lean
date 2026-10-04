import FormalRV.QParamSpecSys.Normalization.NormalizedExecution
import FormalRV.QParamSpecSys.CallExecution.ExecutionCallerFrame

/-! Footprint rules shared by call framing, source normalization and record invariants.
These rules only transport predicates; the canonical execution still checks every use. -/
namespace FormalRV.QParamSpecSys.ExecutionFootprints
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

theorem touched_image {fromEnv toEnv : String → Nat} {source target : SysOp}
    {rename : IdentityTransport.Renaming}
    (image : IdentityTransport.OpImage rename fromEnv toEnv source target) :
    LifetimeFrame.touched toEnv target =
      (LifetimeFrame.touched fromEnv source).map rename.qubit := by
  simp only [LifetimeFrame.touched, LifetimeFrame.opened, image.allocated, image.work,
    image.used, image.released, List.map_append]

theorem touched_normalized (env : String → Nat) (op : SysOp) :
    LifetimeFrame.touched env
        (PayloadNormalization.operation env (OperandNormalization.operation env op)) =
      LifetimeFrame.touched env op := by
  have payload (item : SysOp) :
      LifetimeFrame.touched env (PayloadNormalization.operation env item) =
        LifetimeFrame.touched env item := by
    simp only [LifetimeFrame.touched, LifetimeFrame.opened, PayloadNormalization.allocations,
      PayloadNormalization.uses, PayloadNormalization.releases]
    rfl
  rw [payload, touched_image (OperandNormalization.forward env op),
    OperandNormalization.qubit_fn, List.map_id]

theorem touched_shift (env : String → Nat) (epoch : Nat) (op : SysOp) :
    LifetimeFrame.touched env (ClockTranslation.operation env epoch op) =
      LifetimeFrame.touched env op := rfl

/-- A caller establishes separation from the compact normalized implementation once. -/
theorem apart_normalized {env : String → Nat} {ops : List SysOp} {foreign : List Lease}
    (apart : LifetimeFraming.apart env foreign (NormalizedExecution.operations env ops)) :
    LifetimeFraming.apart env foreign ops := by
  intro op member key touched
  apply apart (PayloadNormalization.operation env (OperandNormalization.operation env op))
    (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨op, member, rfl⟩, rfl⟩) key
  simpa only [touched_normalized] using touched

theorem traffic_normalized (env : String → Nat) (op : SysOp) :
    ProtocolFraming.traffic env
        (PayloadNormalization.operation env (OperandNormalization.operation env op)) =
      ProtocolFraming.traffic env op := by
  change Protocol.recordKeys env (OperandNormalization.operation env op).reads ++
      Protocol.recordKeys env (OperandNormalization.operation env op).writes = _
  rw [(OperandNormalization.forward env op).reads,
    (OperandNormalization.forward env op).writes, OperandNormalization.classical_fn]
  simp only [List.map_id]
  rfl

/-- Normalizing addresses cannot hide traffic from a caller's record separation check. -/
theorem traffic_of_normalized {env : String → Nat} {ops : List SysOp}
    {predicate : Protocol.RecordKey → Prop}
    (checked : ∀ op ∈ NormalizedExecution.operations env ops,
      ∀ key ∈ ProtocolFraming.traffic env op, predicate key) :
    ∀ op ∈ ops, ∀ key ∈ ProtocolFraming.traffic env op, predicate key := by
  intro op member key touched
  apply checked (PayloadNormalization.operation env (OperandNormalization.operation env op))
    (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨op, member, rfl⟩, rfl⟩) key
  simpa only [traffic_normalized] using touched

theorem record_invariant {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {before after : Protocol.State} {predicate : Protocol.RecordKey → Prop}
    (ran : Protocol.run timing env ops before = some after)
    (initial : ∀ record ∈ before.records, predicate record.key)
    (writes : ∀ op ∈ ops, ∀ key ∈ Protocol.recordKeys env op.writes, predicate key) :
    ∀ record ∈ after.records, predicate record.key := by
  have advance (state : Protocol.State) (op : SysOp)
      (old : ∀ record ∈ state.records, predicate record.key)
      (new : ∀ key ∈ Protocol.recordKeys env op.writes, predicate key) :
      ∀ record ∈ (Protocol.advance timing env state op).records, predicate record.key := by
    cases kind : op.kind <;> simp only [Protocol.advance, kind]
    all_goals first
      | intro record member
        rcases List.mem_append.mp member with prior | fresh
        · exact old record prior
        · obtain ⟨key, present, rfl⟩ := List.mem_map.mp fresh
          exact new key present
      | intro record member
        obtain ⟨prior, present, rfl⟩ := List.mem_map.mp member
        split <;> exact old prior present
  induction ops generalizing before with
  | nil => cases Option.some.inj ran; exact initial
  | cons op rest ih =>
      obtain ⟨next, stepped, tail⟩ := Option.bind_eq_some_iff.mp ran
      apply ih tail
      · rw [Protocol.step_eq_advance stepped]
        exact advance before op initial (writes op (by simp))
      · exact fun item present ↦ writes item (by simp [present])

#verify_clean touched_image
#verify_clean touched_normalized
#verify_clean touched_shift
#verify_clean apart_normalized
#verify_clean traffic_normalized
#verify_clean traffic_of_normalized
#verify_clean record_invariant
end FormalRV.QParamSpecSys.ExecutionFootprints
