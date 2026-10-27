import FormalRV.Descent.Passes.LibRowsRead

/-!
# Zhou2025 gadget rows read from the program files

This module reads the Zhou2025 rows and tables from `Zhou2025.prog` and `Zhou2025.qppm` with `lib_rows_def`,
as the constants under the prefix `xZH`. It is a module of its own so that the readers run beside light
imports.
-/

set_option maxRecDepth 100000

namespace FormalRV.Audit.Zhou2025.Compilation.GadgetRows

lib_rows_def xZH from "FormalRV/Audit/Zhou2025/Zhou2025.prog"
  to "FormalRV/Audit/Zhou2025/Zhou2025.qppm"

end FormalRV.Audit.Zhou2025.Compilation.GadgetRows
