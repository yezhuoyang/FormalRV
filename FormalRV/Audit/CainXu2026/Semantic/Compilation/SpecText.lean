import FormalRV.Descent.Passes.SpecTextAudit
import FormalRV.Audit.CainXu2026.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The spec rows of `CainXu2026.qppm` are the spec rows of `CainXu2026.prog`, transported by P8

`ArtifactIsTheCompilation` pins the artifact's gadget and program bodies to the pass chain.  This
module pins its `spec` blocks to the source's (`Descent/Passes/SpecText.lean`).

`spec_transport_audit` (`Descent/Passes/SpecTextAudit.lean`) declares the parsed rows of both files, checks
the text clause by clause and proves the five theorems every audit states about them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.Compilation.SpecTransport

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Descent.Passes.SpecText
open FormalRV.Audit.CainXu2026.Compilation

spec_transport_audit cxSpecs from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  to "FormalRV/Audit/CainXu2026/CainXu2026.qppm"
  artifact cxArtifact bare []
  counts 64 64 3

end FormalRV.Audit.CainXu2026.Compilation.SpecTransport
