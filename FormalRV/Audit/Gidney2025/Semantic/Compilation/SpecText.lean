import FormalRV.Descent.Passes.SpecTextAudit
import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The spec rows of `Gidney2025.qppm` are the spec rows of `Gidney2025.prog`, transported by P8

`ArtifactIsTheCompilation` pins the artifact's gadget and program bodies to the pass chain.  This
module pins its `spec` blocks to the source's (`Descent/Passes/SpecText.lean`).

`spec_transport_audit` (`Descent/Passes/SpecTextAudit.lean`) declares the parsed rows of both files, checks
the text clause by clause and proves the five theorems every audit states about them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025.Compilation.SpecTransport

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Descent.Passes.SpecText
open FormalRV.Audit.Gidney2025.Compilation

spec_transport_audit g25Specs from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  to "FormalRV/Audit/Gidney2025/Gidney2025.qppm"
  artifact g25Artifact bare ["gidneyAddMeasured", "addConstMeasured"]
  counts 51 53 2

end FormalRV.Audit.Gidney2025.Compilation.SpecTransport
