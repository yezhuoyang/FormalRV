import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedConstantScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryExitScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompareCopyOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompare
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

def site1 (site : GExpr) := (ShorShiftedConstant.exitScope site).next
def site2 (site : GExpr) := (ShorShiftedForwardCarry.exitScope (site1 site)).next
def site3 (site : GExpr) := (ShorShiftedCompareCopy.exitScope (site2 site)).next
def site4 (site : GExpr) := (ShorShiftedCarry.exitScope (site3 site)).next

def records1 (cmap : ToCirc.CMap) (record : GExpr) :=
  ShorShiftedConstant.exitRecords cmap record
noncomputable def records2 (dim D R M : Nat) (cmap : ToCirc.CMap) (off record : GExpr) :=
  ShorShiftedForwardCarry.exitRecords .maj dim D R M cmap off (records1 cmap record).base
noncomputable def records3 (dim D R M : Nat) (cmap : ToCirc.CMap) (off record : GExpr) :=
  ShorShiftedCompareCopy.exitRecords dim D R M cmap off
    (records2 dim D R M cmap off record).base
noncomputable def records4 (dim D R M : Nat) (cmap : ToCirc.CMap) (off record : GExpr) :=
  let r := records3 dim D R M cmap off record
  ShorShiftedCarry.exitRecords .majInv dim D R M r.cmap off r.base

theorem site1_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site1 site).freeVars [] :=
  ShorShiftedConstant.scope_free v site hv hs

theorem site2_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site2 site).freeVars [] :=
  ShorShiftedForwardCarry.scope_fresh v (site1 site) hv (site1_fresh v site hv hs)

theorem site3_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site3 site).freeVars [] :=
  ShorShiftedCompareCopy.scope_fresh v (site2 site) (site2_fresh v site hv hs)

theorem site4_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site4 site).freeVars [] :=
  ShorShiftedCarry.scope_fresh v (site3 site) hv (site3_fresh v site hv hs)

theorem site4_scalar (site : GExpr) (env : VarEnv) :
    (site4 site).eval env [] =
      site.eval env [] + 209 * (GExpr.var "bits").eval env [] + 21 := by
  simp only [site4, site3, site2, site1, ShorShiftedCarry.scope_scalar,
    ShorShiftedCompareCopy.scope_scalar, ShorShiftedForwardCarry.scope_scalar,
    ShorShiftedConstant.scope_eval]
  omega

theorem records4_scalar (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (env : VarEnv) :
    (records4 dim D R M cmap off record).base.eval env [] =
      record.eval env [] + 627 * (GExpr.var "bits").eval env [] + 63 := by
  simp only [records4, records3, records2, records1, ShorShiftedCarry.record_scalar,
    ShorShiftedCompareCopy.record_scalar, ShorShiftedForwardCarry.record_scalar,
    ShorShiftedConstant.record_eval]
  omega

#verify_clean site1_fresh
#verify_clean site2_fresh
#verify_clean site3_fresh
#verify_clean site4_fresh
#verify_clean site4_scalar
#verify_clean records4_scalar
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompare
