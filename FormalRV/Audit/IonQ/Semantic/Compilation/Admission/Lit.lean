import FormalRV.Audit.IonQ.Semantic.Compilation.Inlined
import FormalRV.Descent.Passes.MapInline.MapInlineReflect

/-!
# The inlined source of `IonQ.prog`, as a literal

`iqInlinedLit` is the inlined gadget library as a reflected literal list, for the proofs that read
gadget bodies (admission).  `inlined_lit`: it is the library `Inlined.iqInlinedGadgets`, checked by
the kernel.  `inlined_names`: its 80 gadget names, in order.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.MapInline
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets iqProgram)

gadgets_eval_def iqInlinedLit := (mapInline iqGadgets iqProgram).map Prod.fst

/-- **The literal is the inlined library.** -/
theorem inlined_lit : iqInlinedGadgets = iqInlinedLit := by
  have h : (mapInline iqGadgets iqProgram).map Prod.fst = some iqInlinedLit := by qppm_kernel_rfl
  unfold iqInlinedGadgets
  rw [h]
  rfl

/-- The inlined source's gadget names, in order: the measured adder's nine cells, then the 71
gadgets of the paper's arithmetic. -/
theorem inlined_names : iqInlinedLit.map (·.name) =
    ["gidneyAddNoCarry", "gidneyForward", "gidneyForwardProp", "gidneyFirst", "gidneyInterior",
      "gidneyLast", "finalCxCascade", "gidneyMeasInteriorRev", "gidneyMeasFirstRev", "iqXorConst",
      "iqCxConst", "iqAddCarry", "iqAndRelease", "iqCmpReverse", "iqMbuLT", "iqModAdd",
      "iqModCompl", "iqModSub", "iqTopEqLow", "iqAndLadder", "iqAndLadderRelease", "iqModNeg",
      "iqSquareStep", "iqSquareUnstep", "iqSquare", "iqSquareInv", "iqComplC", "iqLocalAdd",
      "iqWrapAdd", "iqModAddAt", "iqModComplAt", "iqModSubAt", "iqTopEqLowAt", "iqAndLadderAt",
      "iqAndLadderReleaseAt", "iqModNegAt", "iqLocalSub", "iqWrapSub", "iqAddBDigit",
      "iqAddBPlus", "iqAddBMinus", "iqAddCDigit", "iqHsDigit", "iqGDigit", "iqHsCompute",
      "iqHsUncompute", "iqGCompute", "iqGUncompute", "iqAddCMinus", "iqSqLow", "iqSqHigh",
      "iqSqCross", "iqSquareSub", "iqCswap", "iqCmpAnd", "iqCompress6", "iqDecompress6",
      "iqGcdStep", "iqGcdUnstep", "iqGcdStore", "iqGcdFetch", "iqGcdGroup", "iqGcdUngroup",
      "iqGcdRecord", "iqGcdUnrecord", "iqHalveMod", "iqDoubleMod", "iqZeroPSwap", "iqGcdDivAdd",
      "iqGcdDivStep", "iqGcdMulStep", "iqGcdDiv", "iqGcdMul", "iqQrom2", "iqQrom1", "iqXClear",
      "iqPfStep", "iqPfFinish", "iqAddMask", "iqAffineAdd"] := by
  qppm_kernel_rfl

#verify_clean inlined_lit
#verify_clean inlined_names

end FormalRV.Audit.IonQ.Compilation
