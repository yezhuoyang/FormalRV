import FormalRV.Descent.Passes.SpecTextAudit
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The spec rows of `GE2021.qppm` are the spec rows of `GE2021.prog`, transported by P8

`ArtifactIsTheCompilation` pins the artifact's gadget and program bodies to the pass chain.  This
module pins its `spec` blocks to the source's (`Descent/Passes/SpecText.lean`).

`spec_transport_audit` (`Descent/Passes/SpecTextAudit.lean`) declares the parsed rows of both files, checks
the text clause by clause and proves the five theorems every audit states about them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation.SpecTransport

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Descent.Passes.SpecText
open FormalRV.Audit.GidneyEkera2021.Compilation

spec_transport_audit geSpecs from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  to "FormalRV/Audit/GidneyEkera2021/GE2021.qppm"
  artifact geArtifact bare []
  counts 46 46 3

end FormalRV.Audit.GidneyEkera2021.Compilation.SpecTransport
