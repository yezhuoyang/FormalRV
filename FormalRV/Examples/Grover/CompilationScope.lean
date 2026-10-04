import FormalRV.Examples.Grover.ScopedArtifact
import FormalRV.QParamSpecPPM.Allocator.UniformAllocation

/-! Pure parameter-scope checking for the actual allocated Grover target. Keeping
this computation separate avoids importing algorithmic and channel proof modules. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
namespace FormalRV.Examples.Grover.CompilationInputChecks
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.Examples.Grover.ScopedArtifact
def targetCircuit (AB MB M : Nat) : Option Circ :=
  toCircFresh (.lit AB) (.lit MB) (.lit M) body

def targetScope (AB MB M : Nat) : Bool :=
  match targetCircuit AB MB M with
  | none => false
  | some c => c.wellScoped ["n","k","s","anc","rec"] []

set_option maxHeartbeats 16000000 in
theorem target_scope_check (AB MB M : Nat) : targetScope AB MB M = true := by
  simp (config := { maxSteps := 1000000 }) [targetScope,targetCircuit,toCircFresh,allocCircAt,body,
    prepCirc,measPCirc,measPCircAtWire,frameCirc,wireOf,recOf,
    pauliGate,toZBasis,fromZBasis,zGate,sGate,sdgGate,tGate,tdgGate,
    Circ.mzInto,Circ.wellScoped,Circ.freeVars,Circ.arrSyms,
    GExpr.freeVars,GExpr.arrSyms,GPred.freeVars,GPred.arrSyms,mWidth]

theorem target_scope (AB MB M : Nat) (c : Circ) (hc : targetCircuit AB MB M = some c) :
    c.wellScoped ["n","k","s","anc","rec"] [] = true := by
  have h := target_scope_check AB MB M
  simpa only [targetScope,hc] using h

#verify_clean target_scope_check
#verify_clean target_scope
end FormalRV.Examples.Grover.CompilationInputChecks
