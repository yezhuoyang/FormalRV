import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareAssembly

/-! Exact record-name state after the comparison's exposed flag-copy measurements. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem record_names (dim D R M : Nat) (cmap : ToCirc.CMap) :
    (called dim D R M cmap).records.cmap = (copyFlag dim D R M cmap).records.cmap := by
  qppm_kernel_rfl

theorem record_name_count (dim D R M : Nat) (cmap : ToCirc.CMap) :
    (called dim D R M cmap).records.cmap.length = cmap.length + 84 := by
  qppm_prepare_closed []
  all_goals omega

theorem record_names_extension (dim D R M : Nat) (cmap : ToCirc.CMap) :
    (called dim D R M cmap).records.cmap =
      (copyFlag dim D R M cmap).records.cmap.take 42 ++ (prior dim D R M cmap).records.cmap := by
  qppm_kernel_rfl

theorem record_names_changed (dim D R M : Nat) (cmap : ToCirc.CMap) :
    (called dim D R M cmap).records.cmap ≠ cmap := by
  intro h
  have hc := record_name_count dim D R M cmap
  have he := congrArg List.length h
  omega

#verify_clean record_names_extension
#verify_clean record_names_changed
#verify_clean record_names
#verify_clean record_name_count

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare
