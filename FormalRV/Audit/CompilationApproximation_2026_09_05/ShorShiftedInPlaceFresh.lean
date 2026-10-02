import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceOutputs

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem scope_free (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (finalScope site).next.freeVars [] :=
  ShorShiftedMultiplierCall.scope_free v (site2 site) hv (site2_fresh v site hv hs)

theorem record_free (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap) (record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (finalRecords dim D R M cmap record).base.freeVars [] :=
  ShorShiftedMultiplierCall.record_free v dim D R M _ _ hv
    (records2_fresh v dim D R M cmap record hv hr)

theorem record_map (dim D R M : Nat) (cmap : ToCirc.CMap) (record : GExpr) :
    (finalRecords dim D R M cmap record).cmap = cmap := rfl

#verify_clean scope_free
#verify_clean record_free
#verify_clean record_map
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
