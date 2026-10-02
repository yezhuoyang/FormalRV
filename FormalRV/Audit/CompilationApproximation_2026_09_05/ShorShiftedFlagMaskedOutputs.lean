import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMasked

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMasked
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorMaskedInstance

def exitScope (site : GExpr) : CitedCallSemantics.Scope :=
  ⟨ScopedCalls.addIndex site
    (ScopedCalls.mulIndex (.sub (.var "bits") (.lit 0)) (.lit 21)), []⟩

def recordStep : GExpr :=
  ToCirc.recordPitch "b" (.var "bits")
    (summary (standard 23 []) (operands (.lit 0)) (.lit 0)).records

def exitRecords (cmap : ToCirc.CMap) (record : GExpr) : ContextualAllocation.Cursor :=
  ⟨.add record (.mul (.sub (.var "bits") (.lit 0)) recordStep), cmap⟩

theorem exits (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hs : "b" ∉ site.freeVars []) :
    (certificate value dim D R M cmap off site record hv hs).packet.after = exitScope site ∧
      (certificate value dim D R M cmap off site record hv hs).packet.records =
        exitRecords cmap record := by
  constructor <;> qppm_kernel_rfl

theorem intervals (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hs : "b" ∉ site.freeVars []) (env : VarEnv) :
    (certificate value dim D R M cmap off site record hv hs).packet.lo env =
        R + record.eval env [] ∧
      (certificate value dim D R M cmap off site record hv hs).packet.hi env =
        R + record.eval env [] + 63 * (GExpr.var "bits").eval env [] := by
  constructor <;> qppm_kernel_rfl

theorem error_zero (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hs : "b" ∉ site.freeVars []) (env : VarEnv) :
    ((certificate value dim D R M cmap off site record hv hs).packet.bounds env).error = 0 :=
  (certificate value dim D R M cmap off site record hv hs).packet.error_zero
    (by qppm_kernel_rfl) env

#verify_clean exits
#verify_clean intervals
#verify_clean error_zero
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMasked
