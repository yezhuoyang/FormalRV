import FormalRV.QParamSpecSys.Public.PublicProtocolFromExecution
import FormalRV.QParamSpecSys.Decode.ProtocolRecordBoundary

/-! Export a closed syndrome-producing execution through its public record interface.
The saved execution supplies decoding provenance and deadlines; applying the rule does
not evaluate the instruction list or enumerate record identities. -/
namespace FormalRV.QParamSpecSys.PublicDecodedFromExecution
open FormalRV.System.SysProg Protocol PublicProtocolContract GadgetInterfaceSpec
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Origins (keys : List RecordKey) (state : State) : Prop :=
  ∀ record ∈ state.records, record.decodedAt.isSome = true → record.key ∈ keys

theorem deduplicated_unique {α : Type*} [BEq α] [LawfulBEq α] (keys : List α) :
    keys.eraseDups.Nodup := by
  have loop (items acc : List α) (distinct : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) items acc).Nodup := by
    induction items generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using distinct
    | cons key rest ih =>
      unfold List.eraseDupsBy.loop
      split
      · exact ih _ distinct
      · rename_i absent
        apply ih
        refine List.nodup_cons.mpr ⟨?_, distinct⟩
        intro member
        have present := List.any_eq_true.mpr ⟨key, member, beq_self_eq_true key⟩
        rw [absent] at present
        contradiction
  exact loop keys [] (by simp)

theorem advance_origins (timing : SysParams) (env : String → Nat) (state : State)
    (op : SysOp) (keys : List RecordKey) (before : Origins keys state) :
    Origins (keys ++ decodedBy env op) (advance timing env state op) := by
  intro record member decoded
  cases kind : op.kind <;> simp only [advance, kind] at member
  all_goals first
    | obtain ⟨old, present, equal⟩ := List.mem_map.mp member
      split at equal
      · rename_i hit
        subst record
        apply List.mem_append_right
        simpa only [decodedBy, kind, List.contains_iff_mem] using hit
      · subst record
        exact List.mem_append_left _ (before old present decoded)
    | rcases List.mem_append.mp member with old | fresh
      · exact List.mem_append_left _ (before record old decoded)
      · obtain ⟨key, _, rfl⟩ := List.mem_map.mp fresh
        contradiction

theorem origins {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : State} {keys : List RecordKey}
    (ran : run timing env ops before = some after) (entry : Origins keys before) :
    Origins (keys ++ ops.flatMap (decodedBy env)) after := by
  induction ops generalizing before keys with
  | nil => cases Option.some.inj ran; simpa using entry
  | cons op rest ih =>
    obtain ⟨middle, stepped, tail⟩ := Option.bind_eq_some_iff.mp ran
    have next := advance_origins timing env before op keys entry
    rw [← step_eq_advance stepped] at next
    simpa only [List.flatMap_cons, List.append_assoc] using ih tail next

def Deadlines (finish : Nat) (state : State) : Prop :=
  ∀ record ∈ state.records, ∀ stamp ∈ record.decodedAt, stamp ≤ finish

theorem advance_deadlines (timing : SysParams) (env : String → Nat) (state : State)
    (op : SysOp) (finish : Nat) (before : Deadlines finish state)
    (time : op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish) :
    Deadlines finish (advance timing env state op) := by
  intro record member stamp decoded
  cases kind : op.kind <;> simp only [advance, kind] at member
  all_goals first
    | obtain ⟨old, present, equal⟩ := List.mem_map.mp member
      split at equal
      · subst record
        have same := Option.mem_def.mp decoded
        cases Option.some.inj same
        simpa only [kind] using time
      · subst record; exact before old present stamp decoded
    | rcases List.mem_append.mp member with old | fresh
      · exact before record old stamp decoded
      · obtain ⟨key, _, rfl⟩ := List.mem_map.mp fresh
        contradiction

theorem deadlines {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : State} {finish : Nat} (ran : run timing env ops before = some after)
    (entry : Deadlines finish before)
    (bounded : TextResourceAudit.completionNs timing env ops ≤ finish) :
    Deadlines finish after := by
  have all : ∀ op ∈ ops, op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish := by
    intro op member
    exact (TextResourceAudit.completion_le_iff _ _ _ _).mp bounded _
      (List.mem_map.mpr ⟨op, member, rfl⟩)
  clear bounded
  induction ops generalizing before with
  | nil => cases Option.some.inj ran; exact entry
  | cons op rest ih =>
    obtain ⟨middle, stepped, tail⟩ := Option.bind_eq_some_iff.mp ran
    have next := advance_deadlines timing env before op finish entry (all op (by simp))
    rw [← step_eq_advance stepped] at next
    exact ih tail next (fun item member ↦ all item (by simp [member]))

/-- All outputs are syndrome records, with no borrowed records or pending outputs.
Successful execution, complete decoding, and the checked time bound suffice to seal
the public record contract. No instruction-level obligations reach a caller. -/
def close {declaration : Declaration} {timing : SysParams} {env : String → Nat}
    {start finish : Nat} {ops : List SysOp} {after : State}
    (wellFormed : WellFormed declaration env) (noInputs : declaration.reads = [])
    (noPending : declaration.pending = [])
    (allDecoded : recordKeys env declaration.decodes = outputs declaration env)
    (syndromes : ∀ key ∈ outputs declaration env, key.1 = .syndrome)
    (nonempty : ops ≠ []) (span : start ≤ finish)
    (saved : run timing env ops ⟨[], [], start⟩ = some after)
    (keys : (after.records.map Record.key).Perm (outputs declaration env))
    (complete : Protocol.complete after = true)
    (bounded : TextResourceAudit.completionNs timing env ops ≤ finish) :
    Certificate declaration timing env start finish ops := by
  have ready := ProtocolRecordBoundary.deadline saved (by simp) span bounded
  have stamps := deadlines saved (by simp [Deadlines]) bounded
  have closed (record : Record) (present : record ∈ after.records) :
      record.decodedAt.isSome = true := by
    have shape := syndromes record.key (keys.mem_iff.mp (List.mem_map.mpr ⟨record, present, rfl⟩))
    have good := List.all_eq_true.mp complete record present
    simpa only [shape, bne_self_eq_false, Bool.false_or] using good
  have provenance := origins saved (keys := []) (by simp [Origins])
  have exactDecodes : ((ops.flatMap (decodedBy env)).eraseDups).Perm
      (recordKeys env declaration.decodes) := by
    rw [allDecoded, List.perm_ext_iff_of_nodup (deduplicated_unique _) wellFormed.outputUnique]
    intro key
    rw [List.mem_eraseDups]
    constructor
    · intro touched
      obtain ⟨op, member, decoded⟩ := List.mem_flatMap.mp touched
      apply keys.mem_iff.mp
      apply PublicProtocolFromExecution.traffic_retained saved op member
      apply List.mem_append_left
      cases kind : op.kind <;> simp_all [decodedBy]
    · intro member
      obtain ⟨record, present, equal⟩ := List.mem_map.mp (keys.mem_iff.mpr member)
      simpa only [List.nil_append, equal] using provenance record present (closed record present)
  apply PublicProtocolFromExecution.close wellFormed noInputs exactDecodes nonempty saved
  refine ⟨?_, ready.1, ?_, by simp, ?_, ready.2⟩
  · simpa only [footprint, inputs, noInputs, recordKeys, List.flatMap_nil,
      List.nil_append] using keys
  · intro key member
    rw [allDecoded] at member
    obtain ⟨record, present, equal⟩ := List.mem_map.mp (keys.mem_iff.mpr member)
    obtain ⟨stamp, decoded⟩ := Option.isSome_iff_exists.mp (closed record present)
    apply List.any_eq_true.mpr
    refine ⟨record, present, ?_⟩
    simp only [equal, beq_self_eq_true, Bool.true_and, decoded, Option.any_some,
      decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨ready.1 record present, stamps record present stamp (Option.mem_def.mpr decoded)⟩
  · intro record present _
    have done := closed record present
    simp only [noPending, recordKeys, List.flatMap_nil, List.not_mem_nil, iff_false,
      not_and]
    intro _ empty
    rw [empty] at done
    contradiction

#verify_clean advance_origins
#verify_clean deduplicated_unique
#verify_clean origins
#verify_clean advance_deadlines
#verify_clean deadlines
#verify_clean close
end FormalRV.QParamSpecSys.PublicDecodedFromExecution
