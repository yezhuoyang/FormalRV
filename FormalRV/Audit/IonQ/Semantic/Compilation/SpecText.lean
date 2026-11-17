import FormalRV.Descent.Passes.SpecTextAudit
import FormalRV.Audit.IonQ.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# The spec rows of `IonQ.qppm` are the spec rows of `IonQ.prog`, transported by P8

`ArtifactIsTheCompilation` pins the artifact's gadget and program bodies to the pass chain, on the
inlined source.  This module pins its `spec` blocks to the source's (`Descent/Passes/SpecText.lean`):
map inlining changes no spec block.  The source specifies ten units: the nine cells of the measured
adder it reuses and the program, whose row states its `requires` only.  The 71 gadgets of the
paper's arithmetic have no source row yet and are printed
`ensures unspecified within E_u + 2 * (L_u)`.

`spec_transport_audit` (`Descent/Passes/SpecTextAudit.lean`) declares the parsed rows of both files,
checks the text clause by clause and proves the five theorems every audit states about them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.SpecTransport

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Descent.Passes.SpecText
open FormalRV.Audit.IonQ.Compilation

spec_transport_audit iqSpecs from "FormalRV/Audit/IonQ/IonQ.prog"
  to "FormalRV/Audit/IonQ/IonQ.qppm"
  artifact iqArtifact bare ["iqXorConst", "iqCxConst", "iqAddCarry", "iqAndRelease", "iqCmpReverse", "iqMbuLT", "iqModAdd", "iqModCompl", "iqModSub", "iqTopEqLow", "iqAndLadder", "iqAndLadderRelease", "iqModNeg", "iqSquareStep", "iqSquareUnstep", "iqSquare", "iqSquareInv", "iqComplC", "iqLocalAdd", "iqWrapAdd", "iqModAddAt", "iqModComplAt", "iqModSubAt", "iqTopEqLowAt", "iqAndLadderAt", "iqAndLadderReleaseAt", "iqModNegAt", "iqLocalSub", "iqWrapSub", "iqAddBDigit", "iqAddBPlus", "iqAddBMinus", "iqAddCDigit", "iqHsDigit", "iqGDigit", "iqHsCompute", "iqHsUncompute", "iqGCompute", "iqGUncompute", "iqAddCMinus", "iqSqLow", "iqSqHigh", "iqSqCross", "iqSquareSub", "iqCswap", "iqCmpAnd", "iqCompress6", "iqDecompress6", "iqGcdStep", "iqGcdUnstep", "iqGcdStore", "iqGcdFetch", "iqGcdGroup", "iqGcdUngroup", "iqGcdRecord", "iqGcdUnrecord", "iqHalveMod", "iqDoubleMod", "iqZeroPSwap", "iqGcdDivAdd", "iqGcdDivStep", "iqGcdMulStep", "iqGcdDiv", "iqGcdMul", "iqQrom2", "iqQrom1", "iqXClear", "iqPfStep", "iqPfFinish", "iqAddMask", "iqAffineAdd"]
  counts 10 81 1

end FormalRV.Audit.IonQ.Compilation.SpecTransport
