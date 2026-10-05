/-
  scripts/probes/ProbeCainXuResource.lean — SCRATCH PROBE (delete when done).

  ⚠ **AN OBLIGATION'S SHAPE IS THE PARSE.**  A `_resource_is_the_parse` pin is `rfl` against a
  hand-written list, so writing the list from the `.prog` TEXT and hoping it matches is how a whole
  afternoon goes into a `rfl` that will never close.  Measure it first.

  ⚠ CainXu's `resource` lines carry NINE keys (`toffoli t clifford rot meas depth width ops
  qubits`), where `MeasAdder`'s carry FIVE — so the `rcases` chain in a column proof is nine
  long here, not five, and `specCostOK` constrains only the first five.
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.CainXu2026.ProgramProof

def dump (nm : String) (b : SpecBlock) : IO Unit := do
  IO.println s!"── {nm}   ({b.resource.length} resource keys)"
  for (k, v) in b.resource do
    IO.println s!"     {repr k}  ↦  {repr v}"

def main : IO Unit := do
  dump "qclaInitG" cxInitGReq
  dump "qclaInitP" cxInitPReq
  dump "hadamards" cxHadamardsReq
  dump "qclaSumOut" cxSumOutReq
  dump "qclaSumIn" cxSumInReq
  dump "qclaNotB" cxNotBReq
  dump "qclaMask" cxMaskReq
  dump "qclaFanout" cxFanoutReq
