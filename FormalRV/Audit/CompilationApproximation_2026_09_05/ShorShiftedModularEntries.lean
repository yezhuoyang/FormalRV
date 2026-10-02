import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCondAddScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompareScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtractOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompareScalars

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

def site1 (site : GExpr) := (ShorShiftedCondAdd.finalScope site).next
noncomputable def records1 (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) : ContextualAllocation.Cursor :=
  ShorShiftedCondAdd.finalRecords dim D R M cmap off record

theorem site1_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site1 site).freeVars [] :=
  ShorShiftedCondAdd.scope_free v site hv hs

theorem records1_fresh (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records1 dim D R M cmap off record).base.freeVars [] := by
  apply ShorShiftedCondAdd.record_free _ _ _ _ _ _ _ _ hv
  exact hr

def site2 (site : GExpr) := (ShorShiftedCompare.finalScope (site1 site)).next
noncomputable def records2 (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) : ContextualAllocation.Cursor :=
  let r := records1 dim D R M cmap off record
  ShorShiftedCompare.finalRecords dim D R M r.cmap off r.base

theorem site2_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site2 site).freeVars [] :=
  ShorShiftedCompare.scope_free v (site1 site) hv (site1_fresh v site hv hs)

theorem records2_fresh (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records2 dim D R M cmap off record).base.freeVars [] := by
  apply ShorShiftedCompare.record_free _ _ _ _ _ _ _ _ hv
  exact records1_fresh v dim D R M cmap off record hv hr

def site3 (site : GExpr) := (ShorShiftedFlagCondAdd.finalScope (site2 site)).next
noncomputable def records3 (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) : ContextualAllocation.Cursor :=
  let r := records2 dim D R M cmap off record
  ShorShiftedFlagCondAdd.finalRecords dim D R M r.cmap off r.base

theorem site3_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site3 site).freeVars [] :=
  ShorShiftedFlagCondAdd.scope_free v (site2 site) hv (site2_fresh v site hv hs)

theorem records3_fresh (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records3 dim D R M cmap off record).base.freeVars [] := by
  apply ShorShiftedFlagCondAdd.record_free _ _ _ _ _ _ _ _ hv
  exact records2_fresh v dim D R M cmap off record hv hr

def site4 (site : GExpr) := (ShorShiftedCtrlCompare.finalScope (site3 site)).next
noncomputable def records4 (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) : ContextualAllocation.Cursor :=
  let r := records3 dim D R M cmap off record
  ShorShiftedCtrlCompare.finalRecords dim D R M r.cmap off r.base

theorem site4_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site4 site).freeVars [] :=
  ShorShiftedCtrlCompare.scope_free v (site3 site) hv (site3_fresh v site hv hs)

theorem records4_fresh (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records4 dim D R M cmap off record).base.freeVars [] := by
  apply ShorShiftedCtrlCompare.record_free _ _ _ _ _ _ _ _ hv
  exact records3_fresh v dim D R M cmap off record hv hr

theorem site4_scalar (site : GExpr) (env : VarEnv) :
    (site4 site).eval env [] =
      site.eval env [] + 956 * (GExpr.var "bits").eval env [] + 42 := by
  simp only [site4, site3, site2, site1, ShorShiftedCondAdd.scope_eval,
    ShorShiftedCompare.scope_eval, ShorShiftedFlagCondAdd.scope_eval,
    ShorShiftedCtrlCompare.scope_eval]
  omega

theorem records4_scalar (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (env : VarEnv) :
    (records4 dim D R M cmap off record).base.eval env [] =
      record.eval env [] + 2868 * (GExpr.var "bits").eval env [] + 126 := by
  simp only [records4, records3, records2, records1, ShorShiftedCondAdd.record_eval,
    ShorShiftedCompare.record_eval, ShorShiftedFlagCondAdd.record_eval,
    ShorShiftedCtrlCompare.record_eval]
  omega

#verify_clean site1_fresh
#verify_clean records1_fresh
#verify_clean site2_fresh
#verify_clean records2_fresh
#verify_clean site3_fresh
#verify_clean records3_fresh
#verify_clean site4_fresh
#verify_clean records4_fresh
#verify_clean site4_scalar
#verify_clean records4_scalar
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
