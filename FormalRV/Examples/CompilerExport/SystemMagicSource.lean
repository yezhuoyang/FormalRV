import FormalRV.Examples.CompilerExport.SystemCode

/-! Exact QEC statements passed to the R2 builders for fixture 06's magic preparation.
The indexed prefix includes the same explicit releases as the printed system trace.
This exports a scoped preparation, not a complete QPPM program or injection.
The exporter and association of these values with the target remain a trusted boundary. -/

namespace FormalRV.Examples.CompilerExport.SystemMagicSource

def source : FormalRV.QParamQEC.Syntax.Prog :=
  (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) }))))

def prefixOperationCount : Nat := 61

end FormalRV.Examples.CompilerExport.SystemMagicSource
