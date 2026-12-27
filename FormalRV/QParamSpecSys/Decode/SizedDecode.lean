import FormalRV.QParamSpecSys.Machine.DecoderInputTime
import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-!
# Input phase of an atomic decoder job

This module shows that the explicit input phase of one atomic decoder job uses the canonical opcode,
timing, protocol and machine reservations: `duration`, `decoder_slot`, `traffic`,
`every_duration_lower`, `member_load`, `certificate_lower`, `ready_inputs` and `decoded_at_completion`.
Input bandwidth is conservatively reserved for the whole job; compute follows transfer and its latency
cannot hide insufficient input bandwidth. `ge2021_minimum` evaluates the input finish time for one
parameter set.
-/
namespace FormalRV.QParamSpecSys.SizedDecode
open FormalRV.System.SysProg FormalRV.QEC.Parametric MachineContract
set_option autoImplicit false

theorem duration (timing : SysParams) (env : String → Nat) (rounds input : IdxExpr) :
    opHoldNsAt timing env (.decodeSyndromeInput rounds input) =
      input.eval env + timing.decoderLatencyNs := by simp [opHoldNsAt, Nat.add_comm]

theorem decoder_slot (timing : SysParams) (env : String → Nat) (op : SysOp)
    (rounds input : IdxExpr) (kind : op.kind = .decodeSyndromeInput rounds input) :
    weight timing env .decoders op = 1 := by simp [weight, wDecodeAt, kind]

theorem traffic (timing : SysParams) (env : String → Nat) (op : SysOp)
    (rounds input : IdxExpr) (kind : op.kind = .decodeSyndromeInput rounds input)
    (positive : 0 < input.eval env) :
    weight timing env .classical op =
      ratePerUs (bandBits env op.reads + bandBits env op.writes) (input.eval env) := by
  simp only [weight, kind, Nat.add_zero, max_eq_right (by omega : 1 ≤ input.eval env)]

/-- This bound permits any positive input reservation, not just the compiler's selected one. -/
theorem every_duration_lower (timing : SysParams) (env : String → Nat) (op : SysOp)
    (rounds input : IdxExpr) (bandwidth : Nat)
    (kind : op.kind = .decodeSyndromeInput rounds input)
    (positive : 0 < input.eval env) (capacityPositive : 0 < bandwidth)
    (admitted : weight timing env .classical op ≤ bandwidth) :
    DecoderInputTime.finish (bandBits env op.reads + bandBits env op.writes)
      bandwidth timing.decoderLatencyNs ≤ opHoldNsAt timing env op.kind := by
  rw [traffic timing env op rounds input kind positive] at admitted
  have transfer := DecoderInputTime.every_transfer_lower capacityPositive positive admitted
  rw [kind, duration]
  exact Nat.add_le_add_right transfer _

theorem member_load (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (op : SysOp) (axis : Axis) (extra : Axis → SysOp → Nat)
    (member : op ∈ ops) (positive : 0 < opHoldNsAt timing env op.kind) :
    weight timing env axis op extra ≤
      Laws.loadAt (weight timing env axis (extra := extra)) (traceWindows timing env ops)
        (op.startAt.toNs env) := by
  apply List.le_sum_of_mem
  apply List.mem_map.mpr
  refine ⟨(op.startAt.toNs env, op.startAt.toNs env + opHoldNsAt timing env op.kind, op), ?_, rfl⟩
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_map.mpr ⟨op, member, rfl⟩
  · simp [Laws.covers, positive]

/-- A fully admitted program supplies the decoder's bandwidth premise automatically. -/
theorem certificate_lower {timing : SysParams} {env : String → Nat} {supply : Supply}
    {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat} {p : SysProg}
    (certificate : VerifiedResources.Certificate timing env supply factories dataWidth p)
    (op : SysOp) (member : op ∈ certificate.ops) (rounds input : IdxExpr)
    (kind : op.kind = .decodeSyndromeInput rounds input)
    (positive : 0 < supply.classicalBitsPerUs) :
    DecoderInputTime.finish (bandBits env op.reads + bandBits env op.writes)
      supply.classicalBitsPerUs timing.decoderLatencyNs ≤ opHoldNsAt timing env op.kind := by
  have admitted := certificate.capacity
  simp only [check, Bool.and_eq_true] at admitted
  have timed := List.all_eq_true.mp admitted.1.1 op member
  simp only [MachineContract.timed, kind, Bool.and_eq_true, decide_eq_true_eq] at timed
  apply every_duration_lower timing env op rounds input _ kind timed.1 positive
  have single := member_load timing env certificate.ops op .classical
    (VerifiedResources.factoryDemand factories) member (by simpa only [kind] using! timed.2)
  exact (weight_le_extra timing env .classical op _).trans
    (single.trans (VerifiedResources.services_fit certificate .classical (op.startAt.toNs env)))

theorem ge2021_minimum : DecoderInputTime.finish 19656 192 12000 = 114375 := by
  decide +kernel

theorem ready_inputs {timing : SysParams} {env : String → Nat}
    {before after : Protocol.State} {op : SysOp} {rounds input : IdxExpr}
    (accepted : Protocol.step timing env before op = some after)
    (kind : op.kind = .decodeSyndromeInput rounds input) {key : Protocol.RecordKey}
    (read : key ∈ Protocol.recordKeys env op.reads) :
    ∃ record ∈ before.records, record.key = key ∧ record.readyAt ≤ op.startAt.toNs env := by
  have valid := Protocol.step_valid accepted
  simp only [Protocol.validStep, Bool.and_eq_true] at valid
  have records := valid.1.2
  simp only [Protocol.recordsOK, kind, Bool.and_eq_true] at records
  have ready := List.all_eq_true.mp records.2.2 key read
  simpa [Protocol.rawReady, List.any_eq_true] using! ready

theorem decoded_at_completion {timing : SysParams} {env : String → Nat}
    {before after : Protocol.State} {op : SysOp} {rounds input : IdxExpr}
    (accepted : Protocol.step timing env before op = some after)
    (kind : op.kind = .decodeSyndromeInput rounds input)
    (record : Protocol.Record) (member : record ∈ before.records)
    (read : record.key ∈ Protocol.recordKeys env op.reads) :
    ∃ result ∈ after.records, result.key = record.key ∧
      result.decodedAt = some (op.startAt.toNs env + opHoldNsAt timing env op.kind) := by
  refine ⟨{record with decodedAt := some (op.startAt.toNs env + opHoldNsAt timing env op.kind)},
    ?_, rfl, rfl⟩
  rw [Protocol.step_eq_advance accepted]
  simp only [Protocol.advance, kind]
  apply List.mem_map.mpr
  exact ⟨record, member, by simp [read]⟩

#verify_clean duration
#verify_clean decoder_slot
#verify_clean traffic
#verify_clean every_duration_lower
#verify_clean member_load
#verify_clean certificate_lower
#verify_clean ge2021_minimum
#verify_clean ready_inputs
#verify_clean decoded_at_completion
end FormalRV.QParamSpecSys.SizedDecode
