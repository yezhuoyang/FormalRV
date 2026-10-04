import FormalRV.Examples.GE2021PreparationShared.PreparationLoop
import FormalRV.QParamSpecSys.Public.PublicRecordIterations
import FormalRV.QParamSpecSys.Decode.ProtocolDecoderAssembly
import FormalRV.QParamSpecSys.Execution.ProtocolBandValidity
import FormalRV.QParamSpecSys.Materialize.SourceLoopFamily

/-! Syndrome and decoder composition for the actual preparation maintenance loop. Each
extraction is used only through its public certificate. Index arithmetic proves all repetitions;
neither the extraction implementation nor the list of loop iterations is evaluated here. -/
namespace FormalRV.Examples.GE2021PreparationShared.PreparationProtocol
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open Protocol PublicProtocolContract PublicRecordIterations
open PreparationLoop (epoch)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def declaration (batch round : Nat) :=
  PlacementMemory.declaration 0 ((batch * 3 + round) * 728 + 729) ((batch * 3 + round) * 728)

def roundOps (globals : Bindings) (batch round : Nat) :=
  PlacementTemplate.ops globals 0 ((batch * 3 + round) * 728 + 729)
    ((batch * 3 + round) * 728) (epoch batch round)

def rounds (globals : Bindings) (batch count : Nat) :=
  PublicRecordIterations.operations (roundOps globals batch) count

def keys (base width : Nat) := (List.range width).map (fun i ↦ (CReg.syndrome, base + i))

theorem output_keys (env : String → Nat) (batch round : Nat) :
    outputs (declaration batch round) env = keys (2184 * batch + 728 * round) 728 := by
  rw [declaration, PlacementProtocol.outputs_range]
  congr 1
  funext i
  congr 1
  omega

theorem record_keys (env : String → Nat) (batch count : Nat) :
    PublicRecordIterations.records (declaration batch) env count = keys (2184 * batch) (728 * count) := by
  simp only [PublicRecordIterations.records, output_keys, keys]
  exact PublicRecordIterations.ranges .syndrome (2184 * batch) 728 count

theorem fresh (env : String → Nat) (batch a b : Nat) (later : a < b) :
    List.Disjoint (outputs (declaration batch a) env) (outputs (declaration batch b) env) := by
  rw [output_keys, output_keys]
  intro key left right
  obtain ⟨i, hi, ei⟩ := List.mem_map.mp left
  obtain ⟨j, hj, ej⟩ := List.mem_map.mp right
  have hi := List.mem_range.mp hi
  have hj := List.mem_range.mp hj
  have same := congrArg Prod.snd (ei.trans ej.symm)
  omega

theorem ready (globals : Bindings) (batch count : Nat) :
    ∃ after, Protocol.run Input.timing (envOf globals) (rounds globals batch count)
      ⟨[], [], epoch batch 0⟩ = some after ∧
      Ready (keys (2184 * batch) (728 * count)) (epoch batch count) after := by
  have family (i : Nat) (_ : i < count) :
      Certificate (declaration batch i) Input.timing (envOf globals)
        (epoch batch i) (epoch batch (i+1)) (roundOps globals batch i) := by
    have finish : epoch batch (i+1) = epoch batch i + 353800 := by unfold epoch; omega
    rw [finish]
    exact PlacementProtocol.certificate globals _ _ _ _ (PreparationLoop.borrowed_private_separate batch i)
  obtain ⟨after, ran, post⟩ := PublicRecordIterations.iterations Input.timing (envOf globals) count
    (declaration batch) (roundOps globals batch) (epoch batch) family
    (by intro i _; rfl)
    (by intro i _ empty
        have size := PlacementTemplate.operation_count globals 0 ((batch*3+i)*728+729)
          ((batch*3+i)*728) (epoch batch i)
        change (roundOps globals batch i).length = 6084 at size
        rw [empty] at size; cases size)
    (by intro i _; unfold epoch; omega)
    (by intro i j later _; exact fresh _ batch i j later)
  rw [record_keys] at post
  exact ⟨after, ran, post⟩

def decoder (globals : Bindings) (batch : Nat) :=
  instantiateOp ([("rv_maint_decode", batch)] ++ globals) (1073400 * batch) PreparationLoop.decoder

def decoderBand (globals : Bindings) (batch : Nat) :=
  (decoder globals batch).reads.headD ⟨.lit 0, .lit 0, .syndrome⟩

def decoderRounds (globals : Bindings) (batch : Nat) :=
  substIdx (literalBindings ([("rv_maint_decode", batch)] ++ globals)) PreparationLoop.rounds

theorem decoder_kind (globals : Bindings) (batch : Nat) :
    (decoder globals batch).kind = .decodeSyndrome (decoderRounds globals batch) := rfl

theorem decoder_rounds (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    (decoderRounds globals batch).eval (envOf globals) = 3 := by
  change 3 - (3 - (27 - batch * 3)) = 3
  omega

theorem decoder_start (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    (decoder globals batch).startAt.toNs (envOf globals) = epoch batch 3 := by
  change 1073400 * batch + ((3-(3-(27-batch*3)))*353800+1735720) = _
  have count : 3-(3-(27-batch*3)) = 3 := by omega
  rw [count]
  unfold epoch
  omega

theorem decoder_reads (globals : Bindings) (batch : Nat) :
    (decoder globals batch).reads = [decoderBand globals batch] := rfl

theorem decoder_base (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    (decoderBand globals batch).base.eval (envOf globals) = 2184 * batch := by
  change batch*3*728+(1-(3-(3-(27-batch*3)))*728) = _
  omega

theorem decoder_width (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    (decoderBand globals batch).lenOf (envOf globals) = 2184 := by
  change (batch*3*728+(3-(3-(27-batch*3)))*728-1+1) -
    (batch*3*728+(1-(3-(3-(27-batch*3)))*728)) = 2184
  have count : 3-(3-(27-batch*3)) = 3 := by omega
  rw [count]
  omega

theorem decoder_keys (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    recordKeys (envOf globals) (decoder globals batch).reads = keys (2184 * batch) 2184 := by
  rw [decoder_reads]
  simp only [recordKeys, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    bandKeys, decoder_width globals batch legal, decoder_base globals batch legal, keys]
  rfl

def batchOps (globals : Bindings) (batch : Nat) := rounds globals batch 3 ++ [decoder globals batch]

theorem batch_run (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    ∃ after, Protocol.run Input.timing (envOf globals) (batchOps globals batch)
      ⟨[], [], epoch batch 0⟩ = some after ∧
      Ready (keys (2184 * batch) 2184) (epoch (batch+1) 0) after ∧
      Protocol.complete after = true := by
  obtain ⟨before, ran, entry⟩ := ready globals batch 3
  have nonempty : before.records ≠ [] := by
    intro empty
    have size := entry.keys.length_eq
    simp only [empty, List.map_nil, List.length_nil, keys, List.length_map, List.length_range] at size
    omega
  have step := ProtocolDecoderAssembly.step Input.timing (envOf globals) before (decoder globals batch)
    (decoderRounds globals batch) (decoder_kind globals batch) (decoder_rounds globals batch legal ▸ by decide)
    (by rw [decoder_reads]; exact ProtocolBandValidity.single _ _ (by rw [decoder_width globals batch legal]; decide))
    (by rw [decoder_keys globals batch legal]; exact entry.keys.symm)
    nonempty (by rfl) (by rfl)
    (by rw [decoder_start globals batch legal]; exact entry.ready)
    (by rw [decoder_start globals batch legal]; exact entry.clock)
  refine ⟨ProtocolDecoderAssembly.decoded Input.timing (envOf globals) before (decoder globals batch),
    sequence ran (by simp only [Protocol.run, step, Option.bind_some]), ?_,
    ProtocolDecoderAssembly.complete _ _ _ _⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [ProtocolDecoderAssembly.decoded, List.map_map, Function.comp_def] using entry.keys
  · intro record member
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
    have previous := entry.ready old present
    change old.readyAt ≤ _
    unfold epoch at previous ⊢
    omega
  · change (decoder globals batch).startAt.toNs (envOf globals) ≤ _
    rw [decoder_start globals batch legal]
    unfold epoch
    omega

#verify_clean output_keys
#verify_clean record_keys
#verify_clean fresh
#verify_clean ready
#verify_clean decoder_rounds
#verify_clean decoder_start
#verify_clean decoder_base
#verify_clean decoder_width
#verify_clean decoder_keys
#verify_clean batch_run
end FormalRV.Examples.GE2021PreparationShared.PreparationProtocol
