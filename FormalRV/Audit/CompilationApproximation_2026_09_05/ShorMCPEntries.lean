import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopyOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceFresh

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation

def site1 (site : GExpr) : GExpr := (ShorMCPEncodeLoop.finalScope site).next
def records1 (cmap : CMap) (record : GExpr) : Cursor :=
  ShorMCPEncodeLoop.finalRecords cmap record

def site2 (site : GExpr) : GExpr := (ShorMCPControlCopy.exitScope (site1 site)).next
noncomputable def records2 (dim D R M : Nat) (cmap : CMap) (off record : GExpr) : Cursor :=
  let r := records1 cmap record
  ShorMCPControlCopy.exitRecords dim D R M r.cmap off r.base

def site3 (site : GExpr) : GExpr := (ShorShiftedInPlace.finalScope (site2 site)).next
noncomputable def records3 (dim D R M : Nat) (cmap : CMap) (off record : GExpr) : Cursor :=
  let r := records2 dim D R M cmap off record
  ShorShiftedInPlace.finalRecords dim D R M r.cmap r.base

def site4 (site : GExpr) : GExpr := (ShorMCPControlCopy.exitScope (site3 site)).next
noncomputable def records4 (dim D R M : Nat) (cmap : CMap) (off record : GExpr) : Cursor :=
  let r := records3 dim D R M cmap off record
  ShorMCPControlCopy.exitRecords dim D R M r.cmap off r.base

def finalScope (site : GExpr) : Scope := ShorMCPEncodeLoop.finalScope (site4 site)
noncomputable def finalRecords (dim D R M : Nat) (cmap : CMap)
    (off record : GExpr) : Cursor :=
  let r := records4 dim D R M cmap off record
  ShorMCPEncodeLoop.finalRecords r.cmap r.base

theorem site1_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site1 site).freeVars [] :=
  ShorMCPEncodeLoop.scope_free v site hv hs

theorem site2_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site2 site).freeVars [] :=
  ShorMCPControlCopy.scope_fresh v (site1 site) (site1_fresh v site hv hs)

theorem site3_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site3 site).freeVars [] :=
  ShorShiftedInPlace.scope_free v (site2 site) hv (site2_fresh v site hv hs)

theorem site4_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site4 site).freeVars [] :=
  ShorMCPControlCopy.scope_fresh v (site3 site) (site3_fresh v site hv hs)

theorem records1_fresh (v : String) (cmap : CMap) (record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records1 cmap record).base.freeVars [] :=
  ShorMCPEncodeLoop.record_free v cmap record hv hr

theorem records2_fresh (v : String) (dim D R M : Nat) (cmap : CMap) (off record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records2 dim D R M cmap off record).base.freeVars [] :=
  ShorMCPControlCopy.record_fresh v dim D R M _ off _ (records1_fresh v cmap record hv hr)

theorem records3_fresh (v : String) (dim D R M : Nat) (cmap : CMap) (off record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records3 dim D R M cmap off record).base.freeVars [] :=
  ShorShiftedInPlace.record_free v dim D R M _ _ hv
    (records2_fresh v dim D R M cmap off record hv hr)

theorem records4_fresh (v : String) (dim D R M : Nat) (cmap : CMap) (off record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records4 dim D R M cmap off record).base.freeVars [] :=
  ShorMCPControlCopy.record_fresh v dim D R M _ off _
    (records3_fresh v dim D R M cmap off record hv hr)

theorem encode_ground (dim D R M : Nat) (args : List GExpr) :
    FormalRV.QParam.groundAfter (ShorLocalCallees.context dim D R M).gs 34
      (.call "!ctl!encodeAdapter" args MapExpr.idM) = true := by qppm_kernel_rfl

#verify_clean site1_fresh
#verify_clean site2_fresh
#verify_clean site3_fresh
#verify_clean site4_fresh
#verify_clean records1_fresh
#verify_clean records2_fresh
#verify_clean records3_fresh
#verify_clean records4_fresh
#verify_clean encode_ground
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
