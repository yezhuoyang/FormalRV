import FormalRV.Arithmetic.Corpus.CorpusArithCuccaro
import FormalRV.Descent.PPMCompile
import FormalRV.PPM.Syntax.Notation

/-!
# The paper's two-bit Cuccaro PPM instance

This file pins the concrete PPM statistics quoted in the paper to the same
parsed `ccAdder` call used by the canonical semantic proof.  A change to the
source syntax, elaborator, or PPM compiler changes the closed computation and
breaks the theorem.
-/

namespace FormalRV.QParamSpec.CorpusArithCuccaroPPM

open FormalRV.QParamSpec.CorpusArithCuccaro
open FormalRV.QParamSpec.QParamSpec
open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang

/-- The current parser/elaborator path for `ccAdder(2, 0)`. -/
def ccAdderTwoBitParsed : Circ :=
  FormalRV.QParam.elabAt ccGadgets [] 8 [("n", 2), ("base", 0)]
    (.call "ccAdder" [.var "n", .var "base"] .idM)

private def isMeasure : PPMStmt → Bool
  | .measure .. | .measureSel .. | .measureSel2 .. => true
  | _ => false

private def isFrame : PPMStmt → Bool
  | .frame .. => true
  | _ => false

private def isCorrection : PPMStmt → Bool
  | .correct .. | .correctQ .. => true
  | _ => false

private def isUseT : PPMStmt → Bool
  | .useT .. => true
  | _ => false

/-
The exact shape of the compiler output quoted in the paper: total statements,
measurements, unconditional frames, conditional corrections, magic-T uses,
quantum width, classical width, and the combined well-formedness check.
-/
set_option maxRecDepth 10000 in
theorem ccAdder_two_bit_ppm_shape :
    (FormalRV.Descent.Circ.toPPM? [] [] 0 5 0 ccAdderTwoBitParsed).map (fun p =>
      (p.length, p.countP isMeasure, p.countP isFrame, p.countP isCorrection,
        p.countP isUseT, PPMProg.width p, PPMProg.cwidth p, PPMProg.wfAll p))
      = some (272, 152, 16, 76, 28, 81, 152, true) := by
  rfl

#print axioms ccAdder_two_bit_ppm_shape

end FormalRV.QParamSpec.CorpusArithCuccaroPPM
