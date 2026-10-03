import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLeaf

/-! The saved encoding leaf reuses the raw source admission proof. Normalization changes
its target association, while retaining the same actual resource exits and exact bound. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLeaf
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

abbrev exitScope := ShorMCPEncodeLeaf.exitScope
noncomputable abbrev exitRecords := ShorMCPEncodeLeaf.exitRecords
abbrev scope_scalar := ShorMCPEncodeLeaf.scope_scalar
abbrev record_scalar := ShorMCPEncodeLeaf.record_scalar
abbrev scope_fresh := ShorMCPEncodeLeaf.scope_fresh
abbrev record_fresh := ShorMCPEncodeLeaf.record_fresh

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hs : (GExpr.var "r").eval env [] < (GExpr.var "bits").eval env [])
    (hdata : off.eval env [] + 4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + 61 ≤ R)
    (hrec : R + record.eval env [] + 183 ≤ M) (hfit : M < dim) :
    (called dim D R M cmap off site record).packet.conditions env := by
  have h := ShorMCPEncodeLeaf.body_admission dim D R M cmap off site record env
    hs hdata hanc hrec hfit
  unfold called
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, h⟩

theorem exits (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    (called dim D R M cmap off site record).packet.after =
        ShorMCPEncodeLeaf.exitScope site ∧
      (called dim D R M cmap off site record).packet.records =
        ShorMCPEncodeLeaf.exitRecords dim D R M cmap off record := by
  constructor <;> qppm_kernel_rfl

theorem width_eval (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    (called dim D R M cmap off site record).width.eval env [] = 183 := by
  qppm_kernel_rfl

theorem width_freeVars (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    (called dim D R M cmap off site record).width.freeVars [] = [] := by
  qppm_kernel_rfl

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

theorem width_same (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    (called dim D R M cmap off site record).width = (scope (.lit 0)).records := by
  qppm_kernel_rfl

theorem isExact (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    (called dim D R M cmap off site record).packet.isExact = true := by
  qppm_kernel_rfl

#verify_clean width_same
#verify_clean isExact
#verify_clean physical_admission
#verify_clean exits
#verify_clean width_eval
#verify_clean width_freeVars
#verify_clean intervals
#verify_clean error_zero
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLeaf
