import FormalRV.Descent.Passes.LibRowsRead

/-!
# Jacinto2026 gadget rows read from the program files

This module reads the Jacinto2026 rows and tables from `Jacinto2026.prog` and `Jacinto2026.qppm` with
`lib_rows_def`, as the constants under the prefix `xJC`. It is a module of its own so that the readers
run beside light imports.
-/

set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.GadgetRows

lib_rows_def xJC from "FormalRV/Audit/Jacinto2026/Jacinto2026.prog"
  to "FormalRV/Audit/Jacinto2026/Jacinto2026.qppm"

end FormalRV.Audit.Jacinto2026.Compilation.GadgetRows
