import FormalRV.QParamSpecPPM.Surface.PPMCompileNorm
import FormalRV.QParamPPM.ScopedCalls

/-! A syntax-only endpoint through the actual resource allocator. The two app/measurement
normalizations are the existing emitter normalizations. Internal record labels are resolved
by `toCircFresh`, so independently named SSA handles are never equated by erasing instructions.
Source and target gadget environments are supplied independently. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCompilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamSpecPPM.DJTransport

def compileEnv (gs : List GadgetDef) : Option PPMGadgetEnv :=
  gs.mapM fun g => (compilePPM g.body).map fun p => ⟨g.name, g.params, railNorm p⟩

def executable (gs : PPMGadgetEnv) (depth : Nat) (ab mb ma : GExpr)
    (p : QParamPPMAST) : Option Circ := do
  let (body, _) ← inlineCallsScoped gs depth (railNorm p)
  ToCirc.toCircFresh ab mb ma (railNorm body)

def compiledExecutable (gs : List GadgetDef) (depth : Nat) (ab mb ma : GExpr)
    (p : Circ) : Option Circ := do
  let env ← compileEnv gs
  let body ← compilePPM p
  executable env depth ab mb ma body

end FormalRV.QParamSpecPPM.ScopedCompilation
