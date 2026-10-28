import FormalRV.Descent.Passes.SpecTextAudit
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The spec rows of `Jacinto2026.qppm` are the spec rows of `Jacinto2026.prog`, transported by P8

`ArtifactIsTheCompilation` pins the artifact's gadget and program bodies to the pass chain, on the
inlined source.  This module pins its `spec` blocks to the source's (`Descent/Passes/SpecText.lean`):
map inlining changes no spec block.  The source specifies five units (`hadamards`, `jcAdder`,
`jcMultiplyAdd`, `jcRecycled` and the program); the other 24 gadgets are bare.

`spec_transport_audit` (`Descent/Passes/SpecTextAudit.lean`) declares the parsed rows of both files, checks
the text clause by clause and proves the five theorems every audit states about them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.SpecTransport

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Descent.Passes.SpecText
open FormalRV.Audit.Jacinto2026.Compilation

spec_transport_audit jcSpecs from "FormalRV/Audit/Jacinto2026/Jacinto2026.prog"
  to "FormalRV/Audit/Jacinto2026/Jacinto2026.qppm"
  artifact jcArtifact bare ["gidneyForward", "gidneyForwardProp", "gidneyFirst", "gidneyInterior", "gidneyLast", "finalCxCascade", "gidneyMeasReverse", "gidneyMeasLastRev", "gidneyMeasInteriorRev", "gidneyMeasFirstRev", "jcMultiplication", "jcMultiplyAddFull", "jcLookupAdd", "jcLookup", "jcQROM", "jcCarryTail", "jcUnlookup", "jcMeasureX", "jcUnaryInit", "jcUnaryDeinit", "jcCosetInit", "jcScCtrlAddConst", "jcScUncompute", "jcScComparePhase"]
  counts 5 29 2

end FormalRV.Audit.Jacinto2026.Compilation.SpecTransport
