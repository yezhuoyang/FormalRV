import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCells

/-!
# The parsed coherent readout row and its reset guarantee

This module states the parsed coherent readout row and its derived reset guarantee for arithmetic callers:
`mx_source_rows` shows that all authored conditional state rows hold for the maintained readout command, and
`mx_reset_cells` recovers the reset of the measured cells by consuming the actual coherent source row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareReadoutContracts

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open SemanticProof (gMxDescendingReq)
open ResourceProof (gDefs)
open ReadoutGraphAssertions (Values)

/-- All authored conditional state rows hold for the maintained readout command. -/
theorem mx_source_rows (F : Nat) (v : String → Nat) (c : Ctx) (hc : Values c v)
    (hr : c.recBase = v "top") :
    SourceRow gMxDescendingReq gDefs (F + 2) c (v "dim")
      (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) :=
  ReadoutGraphSemantic.state_rows F c v hc hr

/-- Reset of the measured cells is recovered by consuming the actual coherent source row. -/
theorem mx_reset_cells (F : Nat) (v : String → Nat) (c : Ctx) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb") (x : Nat) :
    CellStep (v "dim")
      (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
      (zeroBandCells (v "cb") (v "W") ++ dataCells v x) (dataCells v 0) :=
  ReadoutGraphCells.cells_of_rows F c v hc hr hg ht _ (mx_source_rows F v c hc hr) x

#verify_clean mx_source_rows
#verify_clean mx_reset_cells

end FormalRV.Audit.Gidney2025.HoareReadoutContracts
