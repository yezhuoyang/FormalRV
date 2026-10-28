import FormalRV.Descent.Passes.LibRowsRead

/-!
# CainXu2026 rows and tables read from the source and the artifact

This module runs `lib_rows_def` on `CainXu2026.prog` and `CainXu2026.qppm`, which declares the rows and
tables of the two files as constants (`xCX_formals`, `xCX_source`, `xCX_plan`, `xCX_artifact`, `xCX_defs`,
`xCX_srcDefs`). It is a module of its own so that the file readers run beside light imports.
-/

set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.Compilation.GadgetRows

lib_rows_def xCX from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  to "FormalRV/Audit/CainXu2026/CainXu2026.qppm"

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
