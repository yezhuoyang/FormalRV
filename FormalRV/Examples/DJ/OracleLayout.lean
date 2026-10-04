import FormalRV.Examples.DJ.ScopedArtifact
import FormalRV.QParamSpecPPM.AllocatorTransport.NamedQuarterAllocation

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Examples.DJ.OracleLayout

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.NamedQuarterAllocation
open FormalRV.Examples.DJ.ScopedArtifact

def siteOf (p : QParamPPMAST) : GExpr := match p with
  | .prepMagic _ a => a
  | _ => .lit 0

def site0 : GExpr := siteOf ((pieces oracleBranch)[0]'(by decide))
def site1 : GExpr := siteOf ((pieces oracleBranch)[5]'(by decide))
def site2 : GExpr := siteOf ((pieces oracleBranch)[11]'(by decide))
def m0 : GExpr := .mul (.var "i") (.lit 6)
def m1 : GExpr := .add m0 (.lit 1)
def m2 : GExpr := .add m0 (.lit 2)
def m3 : GExpr := .add m2 (.lit 1)
def m4 : GExpr := .add m0 (.lit 4)
def m5 : GExpr := .add m4 (.lit 1)
def r0 : RotSym := ⟨false, .lit 2, [⟨.var "i", .z, .q⟩, ⟨.var "n", .x, .q⟩]⟩
def r1 : RotSym := ⟨true, .lit 2, [⟨.var "i", .z, .q⟩]⟩
def r2 : RotSym := ⟨true, .lit 2, [⟨.var "n", .x, .q⟩]⟩

/-- Exact source factors, actual fresh ancillas, and unchanged printed SSA record handles. -/
theorem branch_pin : oracleBranch = .seqAll
    (instructions site0 m0 m1 r0 ++ instructions site1 m2 m3 r1 ++
      instructions site2 m4 m5 r2) := by decide

theorem records01 : m0 ≠ m1 := by decide
theorem records23 : m2 ≠ m3 := by decide
theorem records45 : m4 ≠ m5 := by decide
theorem records_distinct : [m0, m1, m2, m3, m4, m5].Nodup := by decide

theorem site0_eval (env : VarEnv) (ae : ArrEnv) :
    site0.eval env ae = 3 * (GExpr.var "n").eval env ae + 3 +
      3 * (GExpr.var "i").eval env ae := by
  simp [site0, siteOf, pieces, oracleBranch, oracleCell, oracleBody, body, nexpr_eval]
  omega

theorem site1_eval (env : VarEnv) (ae : ArrEnv) :
    site1.eval env ae = site0.eval env ae + 1 := by
  simp [site0, site1, siteOf, pieces, oracleBranch, oracleCell, oracleBody, body, nexpr_eval]

theorem site2_eval (env : VarEnv) (ae : ArrEnv) :
    site2.eval env ae = site0.eval env ae + 2 := by
  simp [site0, site2, siteOf, pieces, oracleBranch, oracleCell, oracleBody, body, nexpr_eval]

theorem record_width (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth oracleBranch).eval env ae = 9 := by
  rw [branch_pin]
  rfl

end FormalRV.Examples.DJ.OracleLayout
