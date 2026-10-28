import FormalRV.Descent.Passes.LibRowsRead

/-!
# GE2021 rows and tables read from the source and the artifact

This module runs `lib_rows_def` on `GE2021.prog` and `GE2021.qppm`, which declares the rows and tables of
the two files as constants (`xGE_formals`, `xGE_source`, `xGE_plan`, `xGE_artifact`, `xGE_defs`,
`xGE_srcDefs`). It is a module of its own so that the file readers run beside light imports.
-/

set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows

lib_rows_def xGE from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  to "FormalRV/Audit/GidneyEkera2021/GE2021.qppm"

end FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows
