import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierCallScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapScalars

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation

def site1 (site : GExpr) : GExpr := (ShorShiftedMultiplierLoop.finalScope site).next
noncomputable def records1 (dim D R M : Nat) (cmap : CMap) (record : GExpr) : Cursor :=
  ShorShiftedMultiplierLoop.finalRecords dim D R M cmap record

def site2 (site : GExpr) : GExpr := (ShorShiftedSwapLoop.finalScope (site1 site)).next
noncomputable def records2 (dim D R M : Nat) (cmap : CMap) (record : GExpr) : Cursor :=
  let r := records1 dim D R M cmap record
  ShorShiftedSwapLoop.finalRecords r.cmap r.base

def finalScope (site : GExpr) : Scope := ShorShiftedMultiplierLoop.finalScope (site2 site)
noncomputable def finalRecords (dim D R M : Nat) (cmap : CMap) (record : GExpr) : Cursor :=
  let r := records2 dim D R M cmap record
  ShorShiftedMultiplierLoop.finalRecords dim D R M r.cmap r.base

theorem site1_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site1 site).freeVars [] :=
  ShorShiftedMultiplierCall.scope_free v site hv hs

theorem site2_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site2 site).freeVars [] :=
  ShorShiftedSwapLoop.scope_free v (site1 site) hv (site1_fresh v site hv hs)

theorem records1_fresh (v : String) (dim D R M : Nat) (cmap : CMap) (record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records1 dim D R M cmap record).base.freeVars [] :=
  ShorShiftedMultiplierCall.record_free v dim D R M cmap record hv hr

theorem records2_fresh (v : String) (dim D R M : Nat) (cmap : CMap) (record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records2 dim D R M cmap record).base.freeVars [] :=
  ShorShiftedSwapLoop.record_free v _ _ hv (records1_fresh v dim D R M cmap record hv hr)

theorem multiplication_ground (dim D R M : Nat) (args : List GExpr) :
    FormalRV.QParam.groundAfter (ShorLocalCallees.context dim D R M).gs 39
      (.call "!ctl!modMulConst" args MapExpr.idM) = true := by qppm_kernel_rfl

theorem swap_ground (dim D R M : Nat) (args : List GExpr) :
    FormalRV.QParam.groundAfter (ShorLocalCallees.context dim D R M).gs 33
      (.call "!ctl!swapAccMult" args MapExpr.idM) = true := by qppm_kernel_rfl

#verify_clean site1_fresh
#verify_clean site2_fresh
#verify_clean records1_fresh
#verify_clean records2_fresh
#verify_clean multiplication_ground
#verify_clean swap_ground
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
