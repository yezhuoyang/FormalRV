import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25ProtocolPrefix
import FormalRV.QParamSpecSys.ProtocolDecoderAssembly

/-! Complete physical protocol admission. The actual trailing decoder is assembled from
the saved extraction protocol and the general full-band decoder rule. Producer order is
retained; the decoder reads are proved a permutation of all 624 produced records. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25Protocol
open FormalRV.System.SysProg FormalRV.QParamSpecSys Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

sys_trace tailOps := some (Surface25Trace.ops.drop 5208)
def decoder := tailOps[0]'(by decide +kernel)
def before := Surface25ProtocolPrefix.execution.final
def final := ProtocolDecoderAssembly.decoded timing program.env before decoder

theorem partition : Surface25Trace.ops = Surface25ProtocolPrefix.ops ++ [decoder] := by
  have tail : Surface25Trace.ops.drop 5208 = [decoder] := by rfl
  rw [← tail]
  exact (List.take_append_drop 5208 Surface25Trace.ops).symm

theorem reads_exact : Protocol.recordKeys program.env decoder.reads =
    (List.range 624).map (fun i ↦ ((.syndrome, i) : Protocol.RecordKey)) := by rfl

theorem reads_permutation : (Protocol.recordKeys program.env decoder.reads).Perm
    (before.records.map Protocol.Record.key) := by
  rw [reads_exact]
  have unique := ProtocolSSA.run_unique Surface25ProtocolPrefix.execution.run
    (by simp [Protocol.initial])
  have result := ProtocolDecoderAssembly.record_range before.records .syndrome 0 624
    unique Surface25ProtocolPrefix.record_count (by
      intro record member
      have bound := List.all_eq_true.mp Surface25ProtocolPrefix.record_bounds record member
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at bound
      exact ⟨bound.1, Nat.zero_le _, bound.2⟩)
  simpa only [Nat.zero_add] using result.symm

theorem decoder_bands : Protocol.bandsValid program.env decoder.reads = true := by
  unfold Protocol.bandsValid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  simp only [decide_eq_true_eq, reads_exact]
  exact List.nodup_range.map (fun _ _ equal ↦ (Prod.mk.inj equal).2)

theorem decoder_step : Protocol.step timing program.env before decoder = some final :=
  ProtocolDecoderAssembly.step timing program.env before decoder (.lit 1)
    (by rfl) (by decide +kernel) decoder_bands reads_permutation
    (by decide +kernel) (by rfl) (by rfl)
    Surface25ProtocolPrefix.ready Surface25ProtocolPrefix.clock

def execution : ProtocolAssembly.Execution timing program.env Surface25Trace.ops
    (Protocol.initial []) where
  final := final
  run := by
    rw [partition, Protocol.run_append, Surface25ProtocolPrefix.execution.run, Option.bind_some]
    change (Protocol.step timing program.env before decoder).bind
      (Protocol.run timing program.env []) = some final
    rw [decoder_step]
    rfl

theorem finished : Protocol.complete execution.final = true :=
  ProtocolDecoderAssembly.complete timing program.env before decoder

theorem checked : Protocol.check timing program.env []
    (Materialize.asProgram Surface25Trace.ops) = some execution.final :=
  ProtocolAssembly.closed timing program.env Surface25Trace.ops execution finished

theorem records_unique : (ProtocolSSA.writes program.env Surface25Trace.ops).Nodup :=
  ProtocolSSA.all_writes_unique execution.run (by simp [Protocol.initial])

theorem decoder_end : decoder.startAt.toNs program.env + opHoldNsAt timing program.env
    decoder.kind = 212175 := by decide +kernel

theorem decoded_records : execution.final.records.length = 624 ∧
    execution.final.records.all (fun record ↦ record.decodedAt == some 212175) = true := by
  change (before.records.map _).length = 624 ∧ _
  constructor
  · simpa only [List.length_map] using Surface25ProtocolPrefix.record_count
  · change (before.records.map (fun record ↦
      { record with decodedAt := some (decoder.startAt.toNs program.env +
          opHoldNsAt timing program.env decoder.kind) })).all
      (fun record ↦ record.decodedAt == some 212175) = true
    simp [List.all_map, decoder_end]

#verify_clean partition
#verify_clean reads_exact
#verify_clean reads_permutation
#verify_clean decoder_bands
#verify_clean decoder_step
#verify_clean execution
#verify_clean finished
#verify_clean checked
#verify_clean records_unique
#verify_clean decoder_end
#verify_clean decoded_records
end FormalRV.Audit.SystemPaperInputs.Surface25Protocol
