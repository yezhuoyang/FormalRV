import FormalRV.Compile.Extraction.ExtractionSequenceSSA
import FormalRV.QParamSpecSys.SSA.CursorSSA

/-! Derive extraction-frame separation from the source's explicit scratch/syndrome widths.
The quantum/source coverage checker is unchanged. Local history certificates compose through
the canonical cursor rule; the existing permutation theorem then admits the actual schedule.
This adapter supports contiguous source frames. Sparse layouts need explicit gap reservations
or the more general disjoint-frame rule, not an invented width from target observations.
-/
namespace FormalRV.Compile.ExtractionCursorSSA
open FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamQEC.Syntax (File CodeBlock)
open ExtractionSequence

def sourceWidth (env : String → Nat) (region : Region) : CursorSSA.Cursor :=
  fun space ↦ if space = 2 then
    region.request.site.eanc.map (fun band ↦ band.hi.eval env - band.lo.eval env) |>.getD 0
  else if space = 5 then
    region.request.site.edst.hi.eval env - region.request.site.edst.lo.eval env
  else 0

def blocks (env : String → Nat) (parts : List Region) : List CursorSSA.Block :=
  parts.map (fun part ↦ ⟨sourceWidth env part, part.ops⟩)

theorem trace_exact (env : String → Nat) (parts : List Region) :
    CursorSSA.trace (blocks env parts) = parts.flatMap Region.ops := by
  simp [CursorSSA.trace, blocks, List.flatMap_map]

/-- No pairwise disjointness obligation is passed to the caller. -/
theorem checked {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region} {ops : List SysOp} {base : CursorSSA.Cursor}
    (coverage : ExtractionSequence.check source code timing env parts ops = true)
    (placement : CursorSSA.Placed env base (blocks env parts)) :
    WholeTraceSSA.check env ops = true :=
  CursorSSA.scheduled placement (by
    rw [trace_exact]
    exact ExtractionSequenceSSA.regrouped coverage)

theorem checked_of_local_checks {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {parts : List Region} {ops : List SysOp} {base : CursorSSA.Cursor}
    (coverage : ExtractionSequence.check source code timing env parts ops = true)
    (placement : CursorSSA.check env base (blocks env parts) = true) :
    WholeTraceSSA.check env ops = true :=
  checked coverage (CursorSSA.check_sound placement)

#verify_clean trace_exact
#verify_clean checked
#verify_clean checked_of_local_checks
end FormalRV.Compile.ExtractionCursorSSA
