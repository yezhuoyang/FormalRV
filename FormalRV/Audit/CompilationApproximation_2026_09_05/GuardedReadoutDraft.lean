import FormalRV.QParamSpecPPM.GuardedProductionFrontend
import FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedProducerData

/-! Parametric compilation of the saved Cain/Xu exponent readout, including resource-allocating
conditional CX and its final applied X frame. Only address arithmetic is supplied by this client. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedGuardedReadout

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.GuardedProductionFrontend

def context (dim D n : Nat) : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], dim, D, D+12*n,
    .lit D, .lit (D+3*n), .lit (D+12*n)⟩

def parameters (w nm base rec cb : Nat) : VarEnv :=
  [("wExp", w), ("numMults", nm), ("expWire", base), ("recBase", rec), ("cb", cb)]

noncomputable def generated (dim D n : Nat) :
    Generated (context dim D n) 5 cain_source.body [] cain_target.body :=
  (build (context dim D n) 5 cain_source.body [] cain_target.body).get (by rfl)

theorem parameter_bindings : cain_source.params = cain_target.params := rfl


#verify_clean generated
#verify_clean parameter_bindings

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedGuardedReadout
