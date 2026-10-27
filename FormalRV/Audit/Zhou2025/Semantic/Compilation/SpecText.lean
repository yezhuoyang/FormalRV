import FormalRV.Descent.Passes.SpecTextAudit
import FormalRV.Audit.Zhou2025.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The spec rows of `Zhou2025.qppm` are the spec rows of `Zhou2025.prog`, transported by P8

`ArtifactIsTheCompilation` pins the artifact's gadget and program bodies to the pass chain.  This
module pins its `spec` blocks to the source's (`Descent/Passes/SpecText.lean`).

`spec_transport_audit` (`Descent/Passes/SpecTextAudit.lean`) declares the parsed rows of both files, checks
the text clause by clause and proves the five theorems every audit states about them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Zhou2025.Compilation.SpecTransport

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Descent.Passes.SpecText
open FormalRV.Audit.Zhou2025.Compilation

spec_transport_audit zhSpecs from "FormalRV/Audit/Zhou2025/Zhou2025.prog"
  to "FormalRV/Audit/Zhou2025/Zhou2025.qppm"
  artifact zhArtifact bare []
  counts 42 42 2

end FormalRV.Audit.Zhou2025.Compilation.SpecTransport
