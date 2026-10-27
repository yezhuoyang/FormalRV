import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Verifier.ProofGate

/-!
# Source layout obligations needed by the program's Hoare chain

The program's `q:` width locates its classical records. It must leave room for those records
inside the ambient density dimension. The IQFT workspace precedes the exponent band in the
actual caller layout; its precondition must use that same order.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.CainXu2026.HoareLayout

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning

qparmspec_def topSpec from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cainxu2026"
/-- Record slot zero starts just after the actual quantum allocation. -/
theorem program_quantum_width :
    topSpec.qWidth = some ((SExpr.var "ctrlWire").add (.lit 1)) := rfl

end FormalRV.Audit.CainXu2026.HoareLayout
