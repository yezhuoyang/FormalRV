import FormalRV.Compile.Extraction.ExtractionCursorSSA
import FormalRV.Examples.ExtractionSequence.Three
import FormalRV.Examples.ExtractionSequence.Traffic
import FormalRV.Examples.ExtractionSequence.NestedSteane

namespace FormalRV.Examples.CursorSSA.Extraction
open FormalRV.Compile FormalRV.QParamSpecSys
open FormalRV.Examples.ExtractionSequence
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

theorem varying_source_widths : Three.extractionRegions.map
    (fun part ↦ ExtractionCursorSSA.sourceWidth Three.program.env part 2) = [4, 8, 4] := by
  decide +kernel

theorem source_frame_checks : CursorSSA.check Three.program.env 0
    (ExtractionCursorSSA.blocks Three.program.env Three.extractionRegions) = true := by
  cbv

theorem composed : WholeTraceSSA.check Three.program.env Three.raw = true :=
  ExtractionCursorSSA.checked_of_local_checks Three.qec_extraction_checked source_frame_checks

theorem traffic_frame_checks : CursorSSA.check Traffic.program.env 0
    (ExtractionCursorSSA.blocks Traffic.program.env Traffic.extractionRegions) = true := by
  cbv

theorem traffic_composed : WholeTraceSSA.check Traffic.program.env Traffic.raw = true :=
  ExtractionCursorSSA.checked_of_local_checks Traffic.qec_extraction_checked traffic_frame_checks

theorem steane_frame_checks : CursorSSA.check NestedSteane.program.env 0
    (ExtractionCursorSSA.blocks NestedSteane.program.env NestedSteane.extractionRegions) = true := by
  cbv

theorem steane_composed : WholeTraceSSA.check NestedSteane.program.env NestedSteane.raw = true :=
  ExtractionCursorSSA.checked_of_local_checks NestedSteane.qec_extraction_checked steane_frame_checks

def source_ssa := WholeTraceSSA.source_linked Three.materialized composed
def traffic_source_ssa := WholeTraceSSA.source_linked Traffic.materialized traffic_composed
def steane_source_ssa := WholeTraceSSA.source_linked NestedSteane.materialized steane_composed

#verify_clean varying_source_widths
#verify_clean source_frame_checks
#verify_clean composed
#verify_clean traffic_frame_checks
#verify_clean traffic_composed
#verify_clean steane_frame_checks
#verify_clean steane_composed
#verify_clean source_ssa
#verify_clean traffic_source_ssa
#verify_clean steane_source_ssa
end FormalRV.Examples.CursorSSA.Extraction
