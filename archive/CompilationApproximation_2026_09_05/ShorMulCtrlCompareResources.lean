import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareRecords

/-! Explicit quantitative exit summaries for the actual multiplication controlled comparison. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

theorem scope_exit (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) :
    (called dim D R M cmap).after.next.eval
      (parameters bits N a control scratch w offset site record) [] = site + 956 * bits + 42 := by
  qppm_prepare_closed [context, parameters]
  all_goals omega

theorem record_exit (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) :
    (called dim D R M cmap).records.base.eval
      (parameters bits N a control scratch w offset site record) [] =
        record + 2868 * bits + 126 := by
  qppm_prepare_closed [context, parameters]
  all_goals omega

theorem lower_boundary (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) :
    (called dim D R M cmap).lo
      (parameters bits N a control scratch w offset site record) =
        R + record + 2124 * bits + 63 := by
  qppm_prepare_closed [context, parameters]
  all_goals omega

theorem upper_boundary (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) :
    (called dim D R M cmap).hi
      (parameters bits N a control scratch w offset site record) =
        R + record + 2868 * bits + 126 := by
  qppm_prepare_closed [context, parameters]
  all_goals omega

theorem first_boundary (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) :
    (prior dim D R M cmap).hi (parameters bits N a control scratch w offset site record) =
      (called dim D R M cmap).lo
        (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters]
  all_goals omega

#verify_clean first_boundary
#verify_clean scope_exit
#verify_clean record_exit
#verify_clean lower_boundary
#verify_clean upper_boundary

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare
