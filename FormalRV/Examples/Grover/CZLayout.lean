import FormalRV.Examples.Grover.ScopedArtifact
import FormalRV.QParamSpecPPM.AllocatorTransport.NamedQuarterAllocation

/-! The CZ block in the actual scoped Grover n=2 branch, read from Grover.qppm.
The branch remains inside the original parameter loop; no parameter is specialized here. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Examples.Grover.CZLayout

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.NamedQuarterAllocation
open FormalRV.Examples.Grover.ScopedArtifact

def pieces : QParamPPMAST → List QParamPPMAST
  | .app a b => pieces a ++ pieces b
  | p => [p]

def loop : QParamPPMAST := (pieces body)[1]'(by decide)
def iterate : QParamPPMAST := match loop with
  | .forRange _ _ _ p => p
  | _ => .nop
def mcz : QParamPPMAST := (pieces iterate)[1]'(by decide)
def smallCZ : QParamPPMAST := match mcz with
  | .ite _ _ p => p
  | _ => .nop
def siteOf (p : QParamPPMAST) : GExpr := match p with
  | .prepMagic _ a => a
  | _ => .lit 0
def site0 : GExpr := siteOf ((pieces smallCZ)[0]'(by decide))
def site1 : GExpr := siteOf ((pieces smallCZ)[6]'(by decide))
def site2 : GExpr := siteOf ((pieces smallCZ)[12]'(by decide))
def r0 : RotSym := ⟨true, .add (.lit 0) (.lit 2), [⟨.lit 0, .z, .q⟩]⟩
def r1 : RotSym := ⟨true, .add (.lit 0) (.lit 2), [⟨.lit 1, .z, .q⟩]⟩
def r2 : RotSym := ⟨false, .add (.lit 0) (.lit 2), [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩]⟩

theorem loop_shape : loop = .forRange "r" (.lit 0) (.var "k") iterate := by decide

theorem branch_pin : smallCZ = .seqAll
    (instructions site0 (.lit 0) (.lit 1) r0 ++
      instructions site1 (.lit 2) (.lit 3) r1 ++
      instructions site2 (.lit 4) (.lit 5) r2) := by decide

theorem site1_eval (env : VarEnv) (ae : ArrEnv) : site1.eval env ae = site0.eval env ae+1 := by
  simp [site0, site1, siteOf, pieces, smallCZ, mcz, iterate, loop, body, nexpr_eval]

theorem site2_eval (env : VarEnv) (ae : ArrEnv) : site2.eval env ae = site0.eval env ae+2 := by
  simp [site0, site2, siteOf, pieces, smallCZ, mcz, iterate, loop, body, nexpr_eval]

#verify_clean FormalRV.Examples.Grover.CZLayout.branch_pin
#verify_clean FormalRV.Examples.Grover.CZLayout.site1_eval
#verify_clean FormalRV.Examples.Grover.CZLayout.site2_eval

end FormalRV.Examples.Grover.CZLayout
