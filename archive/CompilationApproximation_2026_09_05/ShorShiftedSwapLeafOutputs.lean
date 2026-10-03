import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLeaf
import FormalRV.QParamSpecPPM.ScopedRunAccounting
import FormalRV.QParamSpecPPM.CitedRunSiteHygiene

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLeaf
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def exitScope (site : GExpr) : CitedCallSemantics.Scope :=
  ⟨ScopedRunAllocation.finalBase site (ScopedCheckedRun.merged source), []⟩

noncomputable def exitRecords (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) : ContextualAllocation.Cursor :=
  PrimitiveRunAllocation.after ((context dim D R M).cfgAt off)
    ⟨record, cmap⟩ (ScopedCheckedRun.merged source)

theorem exits (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    (called dim D R M cmap off site record).packet.after = exitScope site ∧
      (called dim D R M cmap off site record).packet.records =
        exitRecords dim D R M cmap off record := by
  constructor <;> qppm_kernel_rfl

theorem preps : ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged source) = 61 := by
  qppm_kernel_rfl

theorem scope_scalar (site : GExpr) (env : VarEnv) :
    (exitScope site).next.eval env [] = site.eval env [] + 61 := by
  simp only [exitScope, ScopedRunAllocation.finalBase_eval, preps]

theorem record_scalar (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (env : VarEnv) :
    (exitRecords dim D R M cmap off record).base.eval env [] = record.eval env [] + 183 := by
  simp only [exitRecords, ScopedRunAccounting.record_advance, preps]

theorem scope_fresh (v : String) (site : GExpr) (hs : v ∉ site.freeVars []) :
    v ∉ (exitScope site).next.freeVars [] := by
  simpa only [exitScope, ScopedRunAllocation.finalBase_freeVars] using hs

theorem record_fresh (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hr : v ∉ record.freeVars []) :
    v ∉ (exitRecords dim D R M cmap off record).base.freeVars [] := by
  have h : (exitRecords dim D R M cmap off record).base =
      TInjectionPin.advance 183 record := by qppm_kernel_rfl
  rw [h]
  simpa [TInjectionPin.advance, FormalRV.Symbolic.NExpr.freeVars] using hr

theorem intervals (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    (called dim D R M cmap off site record).packet.lo env = R + record.eval env [] ∧
      (called dim D R M cmap off site record).packet.hi env =
        R + record.eval env [] + 183 := by
  constructor <;> qppm_kernel_rfl

theorem error_zero (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    ((called dim D R M cmap off site record).packet.bounds env).error = 0 := by
  qppm_kernel_rfl

theorem isExact (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    (called dim D R M cmap off site record).packet.isExact = true := by
  qppm_kernel_rfl

theorem width_same (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    (called dim D R M cmap off site record).width = (scope (.lit 0)).records := by
  qppm_kernel_rfl

#verify_clean isExact
#verify_clean width_same
#verify_clean exits
#verify_clean preps
#verify_clean scope_scalar
#verify_clean record_scalar
#verify_clean scope_fresh
#verify_clean record_fresh
#verify_clean intervals
#verify_clean error_zero
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLeaf
