import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg

/-!
# Parsed source of the IonQ 2026 logical program

`IonQ.prog` is the windowed double-scalar multiplication of Häner, Tripier, Young et al.
(arXiv:2609.05625v1) on a curve over the field `2^nb - cc`: an initial table lookup, then `nWin`
affine point additions, each of three table lookups, approximate modular additions, subtractions
and a negation, a one-split Karatsuba square-subtract, two in-place multiplications by a recorded
binary GCD, and one phase lookup that repairs the measured lookups, between the readouts of a
windowed semiclassical inverse Fourier transform. These declarations bind the parsed file:
`iqGadgets` (its gadgets and the measured-adder cells it reuses), `iqProgram`, `iqDefs` and the top
specification `iqTop`, which so far states the conditions on the parameters only.
`FormalRV.Targets.IonQ` builds this module. The arithmetic is checked against integer models and
against the group law of secp256k1 by `compiler/analysis/ionq_source`, a finite regression; no
Hoare proof of the program exists yet, and the architecture of the paper is not represented here.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.IonQ.Semantic.Bindings

open FormalRV.Shor.Program.GateLang

prog_env iqGadgets from "FormalRV/Audit/IonQ/IonQ.prog"
prog_def iqProgram from "FormalRV/Audit/IonQ/IonQ.prog"
qparmspec_defs iqDefs from "FormalRV/Audit/IonQ/IonQ.prog"
qparmspec_def iqTop from "FormalRV/Audit/IonQ/IonQ.prog" for "ionq"

/-- The gadgets of the point addition are present in the parsed source. -/
theorem ionq_gadgets_present :
    ["iqModAdd", "iqModSub", "iqModNeg", "iqSquare", "iqSquareSub", "iqGcdRecord", "iqGcdDiv",
      "iqGcdMul", "iqGcdUnrecord", "iqQrom2", "iqPfStep", "iqAffineAdd"].all
      (fun name => (iqGadgets.find? (fun d => d.name == name)).isSome) = true := rfl

end FormalRV.Audit.IonQ.Semantic.Bindings
