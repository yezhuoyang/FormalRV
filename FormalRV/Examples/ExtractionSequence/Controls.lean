import FormalRV.Examples.ExtractionSequence.Three
import FormalRV.Examples.ExtractionSequence.Traffic
import FormalRV.Compile.Extraction.ExtractionSequenceSSA

namespace FormalRV.Examples.ExtractionSequence.Controls
open FormalRV.Compile FormalRV.System.SysProg
open Three
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

theorem omitted_region_refused : ExtractionSequence.check qecSource qecCode timing program.env
    extractionRegions.dropLast raw = false := by decide +kernel

theorem duplicated_instruction_refused :
    ExtractionSequence.check qecSource qecCode timing program.env extractionRegions
      (raw ++ raw.take 1) = false := by decide +kernel

def wrongAxis (op : SysOp) : SysOp :=
  match op.kind with
  | .gate2q 1 => { op with kind := .gate2q 0 }
  | _ => op

def wrongRegions := extractionRegions.map fun part ↦
  { part with dataOps := part.dataOps.map wrongAxis }

-- Both the regions and the whole trace are changed, so this cannot fail just on stale coverage.
theorem wrong_noncss_axis_refused : ExtractionSequence.check qecSource qecCode timing program.env
    wrongRegions (raw.map wrongAxis) = false := by decide +kernel

def wrongDecode (op : SysOp) : SysOp :=
  match op.kind with
  | .decodeSyndrome (.lit 2) => { op with kind := .decodeSyndrome (.lit 1) }
  | _ => op

theorem wrong_decoder_rounds_refused :
    (ExtractionSequence.infer qecSource program.env (raw.map wrongDecode)).isNone = true := by
  decide +kernel

theorem missing_decoders_refused : (ExtractionSequence.infer qecSource program.env
    (raw.filter (fun op ↦ !ExtractionSequence.isDecoder op))).isNone = true := by decide +kernel

def extraSource := { qecSource with body := .seq qecSource.body (.stmt (.frame [])) }

theorem unaccounted_source_instruction_refused :
    (ExtractionSequence.infer extraSource program.env raw).isNone = true := by decide +kernel

theorem same_qec_input : qecSource = Traffic.qecSource := by decide +kernel

theorem local_histories : ∀ part ∈ Traffic.extractionRegions,
    FormalRV.QParamSpecSys.WholeTraceSSA.check Traffic.program.env part.ops = true := by
  have histories : Traffic.extractionRegions.all (fun part ↦ decide
      (FormalRV.QParamSpecSys.WholeTraceSSA.identities Traffic.program.env part.ops).Nodup) =
        true := by decide +kernel
  intro part member
  apply FormalRV.QParamSpecSys.WholeTraceSSA.complete
  exact of_decide_eq_true (List.all_eq_true.mp histories part member)

theorem distinct_frames : Traffic.extractionRegions.Pairwise (fun left right ↦
    List.Disjoint (FormalRV.QParamSpecSys.WholeTraceSSA.identities Traffic.program.env left.ops)
      (FormalRV.QParamSpecSys.WholeTraceSSA.identities Traffic.program.env right.ops)) := by
  simp only [List.disjoint_iff_ne]
  decide +kernel

theorem composed_ssa : FormalRV.QParamSpecSys.WholeTraceSSA.check Traffic.program.env Traffic.raw =
    true := ExtractionSequenceSSA.checked Traffic.qec_extraction_checked
      local_histories distinct_frames

#verify_clean omitted_region_refused
#verify_clean duplicated_instruction_refused
#verify_clean wrong_noncss_axis_refused
#verify_clean wrong_decoder_rounds_refused
#verify_clean missing_decoders_refused
#verify_clean unaccounted_source_instruction_refused
#verify_clean same_qec_input
#verify_clean local_histories
#verify_clean distinct_frames
#verify_clean composed_ssa
end FormalRV.Examples.ExtractionSequence.Controls
