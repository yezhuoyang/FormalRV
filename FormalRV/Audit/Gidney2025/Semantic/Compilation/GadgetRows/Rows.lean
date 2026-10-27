import FormalRV.Descent.Passes.LibRowsRead

/-!
# Gidney2025 rows and tables read from the source and the artifact

This module runs `lib_rows_def` on `Gidney2025.prog` and `Gidney2025.qppm`, which declares the rows and
tables of the two files as constants (`xG25_formals`, `xG25_source`, `xG25_plan`, `xG25_artifact`,
`xG25_defs`, `xG25_srcDefs`). It is a module of its own so that the file readers run beside light imports.
-/

set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025.Compilation.GadgetRows

lib_rows_def xG25 from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  to "FormalRV/Audit/Gidney2025/Gidney2025.qppm"

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
