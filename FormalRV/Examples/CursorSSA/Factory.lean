import FormalRV.QParamSpecSys.SSA.CursorSSA
import FormalRV.Examples.MixedSystemCalls.Proofs

namespace FormalRV.Examples.CursorSSA.Factory
open FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.Examples.MixedSystemCalls
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def isProbe (op : SysOp) : Bool :=
  op.qubits.any (fun site ↦ site.reg == .anc && site.idx.eval mixed_two.program.env < 4) ||
    (op.reads ++ op.writes).any (fun band ↦ band.reg == .syndrome)

def probeWidth : CursorSSA.Cursor := fun space ↦ if space = 2 ∨ space = 5 then 4 else 0
def factoryWidth : CursorSSA.Cursor :=
  fun space ↦ if space = 2 then 6 else if space = 4 then 2 else 0

def blocks : List CursorSSA.Block :=
  [⟨probeWidth, mixed_two.ops.filter isProbe⟩,
   ⟨factoryWidth, mixed_two.ops.filter (fun op ↦ !isProbe op)⟩]

theorem complete_coverage : (CursorSSA.trace blocks).Perm mixed_two.ops := by
  simpa [blocks, CursorSSA.trace] using List.filter_append_perm isProbe mixed_two.ops

theorem local_checks : CursorSSA.check mixed_two.program.env 0 blocks = true := by cbv

theorem composed : WholeTraceSSA.check mixed_two.program.env mixed_two.ops = true :=
  CursorSSA.scheduled (CursorSSA.check_sound local_checks) complete_coverage

def source_ssa := CursorSSA.source_linked mixed_two.materialized
  (CursorSSA.check_sound local_checks) (complete_coverage.trans (by
    rw [mixed_two.selected]
    exact mixed_two.schedule.ops_perm))

theorem exact_exported_width : CursorSSA.total blocks 2 = 10 ∧
    CursorSSA.total blocks 4 = 2 ∧ CursorSSA.total blocks 5 = 4 := by decide +kernel

theorem factory_workspace_cannot_be_omitted : CursorSSA.check mixed_two.program.env 0
    [⟨probeWidth, mixed_two.ops.filter isProbe⟩,
     ⟨(fun space ↦ if space = 2 then 4 else if space = 4 then 2 else 0),
       mixed_two.ops.filter (fun op ↦ !isProbe op)⟩] = false := by cbv

theorem classical_records_cannot_be_omitted : CursorSSA.check mixed_two.program.env 0
    [⟨probeWidth, mixed_two.ops.filter isProbe⟩,
     ⟨(fun space ↦ if space = 2 then 6 else if space = 4 then 1 else 0),
       mixed_two.ops.filter (fun op ↦ !isProbe op)⟩] = false := by cbv

theorem syndrome_records_cannot_be_omitted : CursorSSA.check mixed_two.program.env 0
    [⟨(fun space ↦ if space = 2 then 4 else if space = 5 then 3 else 0),
       mixed_two.ops.filter isProbe⟩,
     ⟨factoryWidth, mixed_two.ops.filter (fun op ↦ !isProbe op)⟩] = false := by cbv

#verify_clean complete_coverage
#verify_clean local_checks
#verify_clean composed
#verify_clean source_ssa
#verify_clean exact_exported_width
#verify_clean factory_workspace_cannot_be_omitted
#verify_clean classical_records_cannot_be_omitted
#verify_clean syndrome_records_cannot_be_omitted
end FormalRV.Examples.CursorSSA.Factory
