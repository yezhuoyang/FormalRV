import FormalRV.Descent.Passes.LibRowsRead

/-! The Jacinto2026 rows and tables read from the files (`lib_rows_def`), as constants: a module of
its own so the readers run beside light imports. -/

set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.GadgetRows

lib_rows_def xJC from "FormalRV/Audit/Jacinto2026/Jacinto2026.prog"
  to "FormalRV/Audit/Jacinto2026/Jacinto2026.qppm"

end FormalRV.Audit.Jacinto2026.Compilation.GadgetRows
