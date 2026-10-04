import FormalRV.QParamSpecSys.SSA.CursorSSA
import FormalRV.Examples.CallProjection.SourceLink

namespace FormalRV.Examples.CursorSSA.Calls
open FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.Examples.CallProjection
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def width (n : Nat) : CursorSSA.Cursor := fun space ↦ if space = 2 then n else 0
def first (op : SysOp) : Bool :=
  op.qubits.any (fun site ↦ site.reg == .anc && site.idx.eval (fun (_ : String) ↦ 0) == 0)
def parts (raw : List SysOp) : List CursorSSA.Block :=
  [⟨width 1, raw.filter first⟩, ⟨width 2, raw.filter (fun op ↦ !first op)⟩]

theorem complete_coverage (raw : List SysOp) : (CursorSSA.trace (parts raw)).Perm raw := by
  simpa [parts, CursorSSA.trace] using List.filter_append_perm first raw

theorem parallel_local_checks : CursorSSA.check Parallel.program.env 0 (parts Parallel.ops) =
    true := by cbv
theorem serial_local_checks : CursorSSA.check Serial.program.env 0 (parts Serial.ops) =
    true := by cbv
theorem nested_local_checks : CursorSSA.check Nested.program.env 0 (parts Nested.ops) =
    true := by cbv

theorem parallel_composed : WholeTraceSSA.check Parallel.program.env Parallel.ops = true :=
  CursorSSA.scheduled (CursorSSA.check_sound parallel_local_checks)
    (complete_coverage Parallel.ops)
theorem serial_composed : WholeTraceSSA.check Serial.program.env Serial.ops = true :=
  CursorSSA.scheduled (CursorSSA.check_sound serial_local_checks)
    (complete_coverage Serial.ops)
theorem nested_composed : WholeTraceSSA.check Nested.program.env Nested.ops = true :=
  CursorSSA.scheduled (CursorSSA.check_sound nested_local_checks)
    (complete_coverage Nested.ops)

def parallel_source_ssa := CursorSSA.source_linked Parallel.materialized
  (CursorSSA.check_sound parallel_local_checks)
  ((complete_coverage Parallel.ops).trans (by
    rw [Parallel.selected]
    exact Parallel.schedule.ops_perm))

def serial_source_ssa := CursorSSA.source_linked Serial.materialized
  (CursorSSA.check_sound serial_local_checks)
  ((complete_coverage Serial.ops).trans (by
    rw [Serial.selected]
    exact Serial.schedule.ops_perm))

def nested_source_ssa := CursorSSA.source_linked Nested.materialized
  (CursorSSA.check_sound nested_local_checks)
  ((complete_coverage Nested.ops).trans (by
    rw [Nested.selected]
    exact Nested.schedule.ops_perm))

theorem total_history_width : CursorSSA.total (parts Parallel.ops) = width 3 := by
  funext space
  simp [CursorSSA.total, parts, width]
  split <;> rfl

/-- The parent reuses its children's proof and exports a single interval. -/
theorem parent_interface : CursorSSA.Placed Nested.program.env 0
    [⟨CursorSSA.total (parts Nested.ops), CursorSSA.trace (parts Nested.ops)⟩] :=
  (CursorSSA.check_sound nested_local_checks).encapsulate

theorem missed_width_refused : CursorSSA.check Parallel.program.env 0
    [⟨width 0, Parallel.ops.filter first⟩,
     ⟨width 2, Parallel.ops.filter (fun op ↦ !first op)⟩] = false := by decide +kernel

theorem cannot_recycle_released_identity : CursorSSA.check Serial.program.env 0
    [⟨width 1, Serial.ops.filter first⟩,
     ⟨width 1, Serial.ops.filter first⟩] = false := by decide +kernel

theorem interleaved_prefix_is_not_one_call : CursorSSA.check Parallel.program.env 0
    [⟨width 1, Parallel.ops.take 2⟩, ⟨width 2, Parallel.ops.drop 2⟩] = false := by cbv

#verify_clean complete_coverage
#verify_clean parallel_local_checks
#verify_clean serial_local_checks
#verify_clean nested_local_checks
#verify_clean parallel_composed
#verify_clean serial_composed
#verify_clean nested_composed
#verify_clean parallel_source_ssa
#verify_clean serial_source_ssa
#verify_clean nested_source_ssa
#verify_clean total_history_width
#verify_clean parent_interface
#verify_clean missed_width_refused
#verify_clean cannot_recycle_released_identity
#verify_clean interleaved_prefix_is_not_one_call
end FormalRV.Examples.CursorSSA.Calls
