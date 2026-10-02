import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellSyntax
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellControlCopyAtOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPScalars

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open CitedCallSemantics ContextualAllocation

def site1 (site : GExpr) : GExpr := (ShorCellControlCopy.exitScope site).next
noncomputable def records1 (dim D R M : Nat) (cmap : ToCirc.CMap) (off record : GExpr) : Cursor :=
  ShorCellControlCopy.exitRecords dim D R M cmap off record

def site2 (site : GExpr) : GExpr := (ShorMCP.finalScope (site1 site)).next
noncomputable def records2 (dim D R M : Nat) (cmap : ToCirc.CMap) (off record : GExpr) : Cursor :=
  let r := records1 dim D R M cmap off record
  ShorMCP.finalRecords dim D R M r.cmap (.add off (.var "m")) r.base

def finalScope (site : GExpr) : Scope := ShorCellControlCopy.exitScope (site2 site)
noncomputable def finalRecords (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) : Cursor :=
  let r := records2 dim D R M cmap off record
  ShorCellControlCopy.exitRecords dim D R M r.cmap off r.base

theorem site1_fresh (v : String) (site : GExpr) (hs : v ∉ site.freeVars []) :
    v ∉ (site1 site).freeVars [] := ShorCellControlCopy.scope_fresh v site hs

theorem site2_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (site2 site).freeVars [] :=
  ShorMCP.scope_free v (site1 site) hv (site1_fresh v site hs)

theorem records1_fresh (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hr : v ∉ record.freeVars []) :
    v ∉ (records1 dim D R M cmap off record).base.freeVars [] :=
  ShorCellControlCopy.record_fresh v dim D R M cmap off record hr

theorem records2_fresh (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (records2 dim D R M cmap off record).base.freeVars [] :=
  ShorMCP.record_free v dim D R M _ (.add off (.var "m")) _ hv
    (records1_fresh v dim D R M cmap off record hr)

#verify_clean site1_fresh
#verify_clean site2_fresh
#verify_clean records1_fresh
#verify_clean records2_fresh
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
