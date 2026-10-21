import FormalRV.Descent.Passes.LibRowsRead

/-! The Zhou2025 rows and tables read from the files (`lib_rows_def`), as constants: a module of
its own so the readers run beside light imports. -/

set_option maxRecDepth 100000

namespace FormalRV.Audit.Zhou2025.Compilation.GadgetRows

lib_rows_def xZH from "FormalRV/Audit/Zhou2025/Zhou2025.prog"
  to "FormalRV/Audit/Zhou2025/Zhou2025.qppm"

end FormalRV.Audit.Zhou2025.Compilation.GadgetRows
