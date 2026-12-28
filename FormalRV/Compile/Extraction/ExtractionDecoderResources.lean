import FormalRV.Compile.Extraction.ExtractionMeasurementCount
import FormalRV.QParamSpecSys.Decode.SizedDecode
import FormalRV.QParamSpecSys.Services.ResourceTransportServices

/-!
# Decoder traffic and resources of accepted extraction

This module connects accepted source extraction to the actual decoder traffic and its resource bound
(`source_payload`, `measured_payload`, `source_transfer_lower`). The same result covers
fixed-latency and explicit-transfer decoders. Physical service capacity comes from the existing
resource certificate for these operations, not a new timing model.
-/

namespace FormalRV.Compile.ExtractionDecoderResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem source_payload
    (accepted : SignedExtraction.check source code timing env dataOps decoder ops = true) :
    ∃ request, DirectExtraction.read source = some request ∧
      bandBits env decoder.reads + bandBits env decoder.writes =
        request.rounds.eval env * code.stabs.length := by
  obtain ⟨request, checks, read, bound, _, decoded, _, _⟩ := SignedExtraction.checked accepted
  refine ⟨request, read, ?_⟩
  have records := congrArg List.length (DirectExtraction.decoder_records decoded)
  rw [ResourceTransport.record_count] at records
  simp only [List.length_map, List.length_range] at records
  have width := bound.2.2.2.2.2.2.2.2.2.2.2.1
  have empty : bandBits env [] = 0 := rfl
  rw [DirectExtraction.decoder_writes decoded, empty, Nat.add_zero, records, width]
  omega

theorem measured_payload
    (accepted : SignedExtraction.check source code timing env dataOps decoder ops = true) :
    bandBits env decoder.reads + bandBits env decoder.writes =
      (dataOps.filter ExtractionMeasurementCount.measured).length := by
  obtain ⟨request, read, payload⟩ := source_payload accepted
  obtain ⟨other, otherRead, measured⟩ := ExtractionMeasurementCount.source_measurements accepted
  have same := Option.some.inj (read.symm.trans otherRead)
  rw [same] at payload
  exact payload.trans measured.symm

theorem source_transfer_lower
    (accepted : SignedExtraction.check source code timing env dataOps decoder ops = true)
    (certificate : VerifiedResources.Certificate timing env supply factories dataWidth program)
    (same : certificate.ops.Perm ops)
    (kind : decoder.kind = .decodeSyndromeInput rounds input)
    (positive : 0 < supply.classicalBitsPerUs) :
    DecoderInputTime.finish (dataOps.filter ExtractionMeasurementCount.measured).length
      supply.classicalBitsPerUs timing.decoderLatencyNs ≤ opHoldNsAt timing env decoder.kind := by
  obtain ⟨_, _, _, _, complete, _, _, _⟩ := SignedExtraction.checked accepted
  have member : decoder ∈ certificate.ops := same.mem_iff.mpr (by simp [complete])
  have lower := SizedDecode.certificate_lower certificate decoder member rounds input kind positive
  rw [measured_payload accepted] at lower
  exact lower

#verify_clean source_payload
#verify_clean measured_payload
#verify_clean source_transfer_lower
end FormalRV.Compile.ExtractionDecoderResources
