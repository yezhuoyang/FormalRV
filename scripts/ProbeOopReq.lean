/- scratch: print the PARSED requires of the two out-of-place blocks. -/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.Audit.CainXu2026.ProgramProof

def main : IO Unit := do
  IO.println "=== qclaOutOfPlace binders ==="
  IO.println (repr cxOutOfPlaceReq.binders)
  IO.println "=== qclaOutOfPlace requires ==="
  IO.println (repr cxOutOfPlaceReq.requires)
  IO.println "=== qclaOutOfPlaceStd binders ==="
  IO.println (repr cxOutOfPlaceStdReq.binders)
  IO.println "=== qclaOutOfPlaceStd requires ==="
  IO.println (repr cxOutOfPlaceStdReq.requires)
  IO.println "=== unit ==="
  IO.println s!"{cxOutOfPlaceReq.unit} / {cxOutOfPlaceStdReq.unit}"
