import FormalRV.Compile.Artifact.ArtifactRenderChunks

/-! Exact-byte and significant-line controls for bounded artifact checks. -/
namespace FormalRV.Examples.CompilerExport.TextChunks
open FormalRV.Compile
set_option maxRecDepth 100000

artifact_checked_text edge := "# header\r\n  prepare |+> -> ancilla[0,1)  # x\r\n\t\nλ😀\n"
artifact_line_text_def rawEdge := "# header\r\n  prepare |+> -> ancilla[0,1)  # x\r\n\t\nλ😀\n"
theorem raw_edge_matches : rawEdge = edge := by rfl

theorem edge_bytes :
    edge = "# header\r\n  prepare |+> -> ancilla[0,1)  # x\r\n\t\nλ😀\n" := by decide +kernel

artifact_render_checked edge_rendered :
  [("  prepare |+>" ++ " -> ancilla[0,1)").toList, "λ😀".toList] against edge.rows

theorem preparation_change_refused :
    edge.rows ≠ ["  prepare |0> -> ancilla[0,1)".toList, "λ😀".toList] := by decide +kernel

theorem missing_instruction_refused : edge.rows ≠ ["λ😀".toList] := by decide +kernel

theorem changed_indentation_refused :
    edge.rows ≠ ["prepare |+> -> ancilla[0,1)".toList, "λ😀".toList] := by decide +kernel

artifact_checked_text empty := ""
artifact_line_text_def rawEmpty := ""
theorem raw_empty_matches : rawEmpty = empty := by rfl
theorem empty_bytes : empty = "" := by decide +kernel
theorem empty_rows : empty.rows = [] := by decide +kernel

artifact_checked_text single := "X"
artifact_line_text_def rawSingle := "X"
theorem raw_single_matches : rawSingle = single := by rfl
theorem no_final_newline : single = "X" := by decide +kernel
artifact_render_checked single_rendered : ["X".toList] against single.rows

artifact_checked_text duplicates := "X\n\nX\n"
artifact_line_text_def rawDuplicates := "X\n\nX\n"
theorem raw_duplicates_match : rawDuplicates = duplicates := by rfl
artifact_render_checked duplicates_rendered : ["X".toList, "X".toList] against duplicates.rows
theorem duplicate_not_dropped : duplicates.rows ≠ single.rows := by decide +kernel

#verify_clean edge.checked
#verify_clean raw_edge_matches
#verify_clean raw_empty_matches
#verify_clean raw_single_matches
#verify_clean raw_duplicates_match
#verify_clean edge_bytes
#verify_clean edge_rendered
#verify_clean preparation_change_refused
#verify_clean missing_instruction_refused
#verify_clean changed_indentation_refused
#verify_clean empty.checked
#verify_clean empty_bytes
#verify_clean empty_rows
#verify_clean single.checked
#verify_clean no_final_newline
#verify_clean single_rendered
#verify_clean duplicates.checked
#verify_clean duplicates_rendered
#verify_clean duplicate_not_dropped

-- Exercise refusal by the actual command, not only inequality of the proposed rows.
/-- error: Tactic `decide` proved that the proposition
  False
is false -/
#guard_msgs in
artifact_render_checked changed_preparation_must_fail :
  ["  prepare |0> -> ancilla[0,1)".toList, "λ😀".toList] against edge.rows

/-- error: artifact_render_checked: line count mismatch at line 2 -/
#guard_msgs in
artifact_render_checked dropped_instruction_must_fail :
  ["  prepare |+> -> ancilla[0,1)".toList] against edge.rows
end FormalRV.Examples.CompilerExport.TextChunks
