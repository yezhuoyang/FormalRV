import FormalRV.Examples.GE2021Round.Repetition
import FormalRV.QParamSpecSys.Decode.ProtocolDecoderInputAssembly
import FormalRV.QParamSpecSys.Execution.ProtocolBandValidity

/-! Close all pending extraction records with one arbitrarily sized decoder. The proof works
for every positive round count and positive input duration. It proves protocol execution, not
service admission: the caller must still reserve sufficient input bandwidth and a decoder slot. -/
namespace FormalRV.Examples.GE2021Round.RepetitionDecode
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Resource Repetition
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def decoder (n inputNs : Nat) : SysOp where
  kind := .decodeSyndromeInput (.lit n) (.lit inputNs)
  qubits := []
  reads := [⟨.lit 0, .lit (728 * n - 1), .syndrome⟩]
  startAt := ⟨.lit (353800 * n), .ns⟩

theorem local_ready : ∀ record ∈ LeafExecution.saved.protocolAfter.records,
    record.readyAt ≤ 353800 := by
  have checked : LeafExecution.saved.protocolAfter.records.all (fun record ↦
      decide (record.readyAt ≤ 353800)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem records_bounds (n : Nat) (record : Protocol.Record)
    (member : record ∈ (List.range n).flatMap (fun i ↦
      (ClockTranslation.protocol (353800 * i) (saved i).protocolAfter).records)) :
    record.key.1 = .syndrome ∧ record.key.2 < 728 * n ∧ record.readyAt ≤ 353800 * n := by
  obtain ⟨i, index, found⟩ := List.mem_flatMap.mp member
  obtain ⟨moved, movedMember, rfl⟩ := List.mem_map.mp found
  obtain ⟨original, localMember, rfl⟩ := List.mem_map.mp movedMember
  have indexBound := List.mem_range.mp index
  have keyBound := local_records original localMember
  have timeBound := local_ready original localMember
  change original.key.1 = .syndrome ∧ original.key.2 + 728 * i < 728 * n ∧
    original.readyAt + 353800 * i ≤ 353800 * n
  exact ⟨keyBound.1, by omega, by omega⟩

theorem all_counts (n inputNs : Nat) (positive : 0 < n) (inputPositive : 0 < inputNs) :
    ∃ after : Protocol.State,
      Protocol.run timing program.env (operations n ++ [decoder n inputNs])
        (Protocol.initial []) = some after ∧ Protocol.complete after = true ∧
      after.records.length = 728 * n := by
  obtain ⟨run, ready, records⟩ := Repetition.all_counts n
  have count : run.protocolAfter.records.length = 728 * n := by
    rw [records]
    exact record_count n
  have bounds : ∀ record ∈ run.protocolAfter.records,
      record.key.1 = .syndrome ∧ record.key.2 < 728 * n ∧
        record.readyAt ≤ 353800 * n := by
    intro record member
    rw [records] at member
    exact records_bounds n record member
  have covered := ProtocolDecoderAssembly.record_range run.protocolAfter.records .syndrome 0
    (728 * n) (ProtocolSSA.run_unique run.protocol (by decide +kernel)) count
    (fun record member ↦ ⟨(bounds record member).1, Nat.zero_le _,
      by simpa only [Nat.zero_add] using (bounds record member).2.1⟩)
  have width : 728 * n - 1 + 1 = 728 * n := by omega
  have bandWidth : (⟨.lit 0, .lit (728 * n - 1), .syndrome⟩ : RecordBand).lenOf program.env =
      728 * n := by simpa [RecordBand.lenOf, nexpr_eval] using width
  have bandReads : Protocol.recordKeys program.env (decoder n inputNs).reads =
      (List.range (728 * n)).map (fun i ↦ (CReg.syndrome, 0 + i)) := by
    simp only [decoder, Protocol.recordKeys, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Protocol.bandKeys, bandWidth, nexpr_eval]
  have accepted := ProtocolDecoderInputAssembly.step timing program.env run.protocolAfter
    (decoder n inputNs) (.lit n) (.lit inputNs) rfl positive inputPositive
    (ProtocolBandValidity.single program.env _ (by rw [bandWidth]; omega))
    (by rw [bandReads]; exact covered.symm)
    (by intro empty; simp only [empty, List.length_nil] at count; omega) rfl rfl
    (fun record member ↦ (bounds record member).2.2) ready.protocolClock
  refine ⟨ProtocolDecoderAssembly.decoded timing program.env run.protocolAfter (decoder n inputNs),
    ?_, ProtocolDecoderAssembly.complete _ _ _ _, ?_⟩
  · rw [Protocol.run_append, run.protocol, Option.bind_some]
    simp only [Protocol.run, accepted, Option.bind_some]
  · simpa only [ProtocolDecoderAssembly.decoded, List.length_map] using count

#verify_clean local_ready
#verify_clean records_bounds
#verify_clean all_counts
end FormalRV.Examples.GE2021Round.RepetitionDecode
