import FormalRV.QParamSpecPPM.ClosedBranchInterpretation
import FormalRV.QParamSpecPPM.RzTruncationPacket

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseData

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM

def sourceBody : Circ := .ite (.nonzero (.var "d"))
  (.seq (.Rz (.lit 0) (.var "k"))
    (.call "phase" [.sub (.var "d") (.lit 1), .var "k"] MapExpr.idM)) .skip

def sourceGadget : GadgetDef := { name := "phase", params := ["d", "k"], body := sourceBody }
def sourceGadgets : GadgetEnv := [sourceGadget]

def rawBody : QParamPPMAST := (Circ.toQParamPPMAST sourceBody).get (by decide)
def rawGadgets : PPMGadgetEnv := [⟨"phase", ["d", "k"], rawBody⟩]

def resolvedBody : QParamPPMAST := .ite (.nonzero (.var "d"))
  (.app .nop (.call "phase" [.sub (.var "d") (.lit 1), .var "k"] MapExpr.idM)) .nop

def resolvedGadgets : PPMGadgetEnv := [⟨"phase", ["d", "k"], resolvedBody⟩]

theorem compilation : Circ.toQParamPPMAST sourceBody = some rawBody := by rfl
theorem library : Synthesis.resolveGadgets Synthesis.truncate rawGadgets =
    some resolvedGadgets := by rfl

def source (n : Nat) : Circ := .call "phase" [.lit n, .var "k"] MapExpr.idM
def target (n : Nat) : QParamPPMAST := .call "phase" [.lit n, .var "k"] MapExpr.idM

theorem program_compilation (n : Nat) : Circ.toQParamPPMAST (source n) = some (target n) := by rfl
theorem program_resolution (n : Nat) : Synthesis.resolve Synthesis.truncate (target n) =
    some (target n) := rfl

#verify_clean compilation
#verify_clean library
#verify_clean program_compilation
#verify_clean program_resolution

end FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseData
