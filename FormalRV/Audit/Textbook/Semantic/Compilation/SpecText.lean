import FormalRV.Descent.Passes.SpecTextAudit
import FormalRV.Audit.Textbook.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The spec rows of `Textbook.qppm` are the spec rows of `Shor.prog`, transported by P8

`ArtifactIsTheCompilation` pins the artifact's gadget and program bodies to the pass chain behind
control elimination.  This module pins its `spec` blocks to the source's
(`Descent/Passes/SpecText.lean`).

`spec_transport_audit` (`Descent/Passes/SpecTextAudit.lean`) declares the parsed rows of both files, checks
the text clause by clause and proves the five theorems every audit states about them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation.SpecTransport

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Descent.Passes.SpecText
open FormalRV.Audit.Vanilla.Compilation

spec_transport_audit vaSpecs from "FormalRV/Audit/Textbook/Textbook.prog"
  to "FormalRV/Audit/Textbook/Textbook.qppm"
  artifact vaArtifact bare ["!ctl!swapAccMult", "!ctl!ctrlCompare", "!ctl!condSub", "!ctl!MAJinv", "!ctl!majChainInv", "!ctl!prepConst", "!ctl!compareConst", "!ctl!UMA", "!ctl!umaChainRev", "!ctl!MAJ", "!ctl!majChain", "!ctl!adder", "!ctl!prepMasked", "!ctl!condAdd", "!ctl!cAddModN", "!ctl!modMulConst", "!ctl!modMulInPlace", "!ctl!qubitSwap", "!ctl!revRegSwap", "!ctl!encodeAdapter", "!ctl!modMulMCP"]
  counts 26 47 2

end FormalRV.Audit.Vanilla.Compilation.SpecTransport
