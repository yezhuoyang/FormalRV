import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopLower2

/-!
# The program `alicebob` as parsed

This module parses the top program of `AliceBob.prog` as `abProgC` and shows that it is Gidney2025's
top program with the call `abApproxModexp` in place of `gApproxModexp` (`abProgC_eq`, by Gidney2025's
`progWith` of `Composition/Top/TopLower2`). `TopSemantic` lowers it in this program's gadget table.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Top

open FormalRV.Audit.Gidney2025.TopFramed (progWith)

prog_def abProgC from "FormalRV/Audit/AliceBob/AliceBob.prog"

/-- the parsed program is Gidney2025's top program with the call `abApproxModexp` -/
theorem abProgC_eq : abProgC = progWith "abApproxModexp" := rfl

#verify_clean abProgC_eq

end FormalRV.Audit.AliceBob.Semantic.Top
