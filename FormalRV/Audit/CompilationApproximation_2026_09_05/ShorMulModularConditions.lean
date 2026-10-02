import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularAssembly
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareResources

/-! Every generated admission condition for multiplication's guarded modular addition. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

attribute [local irreducible] ShorMultiplicationCondAdd.called ShorMultiplicationCompare.called
  ShorMultiplicationSubtract.called ShorMultiplicationCtrlCompare.called copyFlag

theorem work_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch)
    (hcs : control ≠ scratch) (hfc : control ≠ 1)
    (hanc : D + site + 956 * bits + 63 ≤ R)
    (hrec : R + record + 2868 * bits + 189 ≤ M) (hfit : M < dim) :
    (work dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  have h1 := ShorMultiplicationCondAdd.conditions
    dim D R M bits N a control scratch w offset site record cmap
    hw hdata hc hs hcontrol hscratch hcs (by omega) (by omega) hfit
  have h2 := ShorMultiplicationCompare.conditions
    dim D R M bits N a control scratch w offset site record cmap
    (by omega) hc hs (by omega) hscratch hcs hfc (by omega) (by omega) hfit
  have h3 := ShorMultiplicationSubtract.conditions
    dim D R M bits N a control scratch w offset site record cmap
    (by omega) hc hs (by omega) hscratch hcs hfc (by omega) (by omega) hfit
  have h4 := ShorMultiplicationCtrlCompare.conditions
    dim D R M bits N a control scratch w offset site record cmap
    hw hdata hc hs hcontrol hscratch hcs hfc (by omega) (by omega) hfit
  have h5 := copy_conditions dim D R M bits N a control scratch w offset site record cmap
    hw hdata hc hcontrol hfc hanc hrec hfit
  exact ⟨h1, h2, h3, h4, h5,
    ShorMultiplicationCompare.first_boundary
      dim D R M bits N a control scratch w offset site record cmap,
    ShorMultiplicationSubtract.first_boundary
      dim D R M bits N a control scratch w offset site record cmap,
    ShorMultiplicationCtrlCompare.first_boundary
      dim D R M bits N a control scratch w offset site record cmap,
    previous_boundary dim D R M bits N a control scratch w offset site record cmap⟩

attribute [local irreducible] work

theorem conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch)
    (hcs : control ≠ scratch) (hfc : control ≠ 1)
    (hanc : D + site + 956 * bits + 63 ≤ R)
    (hrec : R + record + 2868 * bits + 189 ≤ M) (hfit : M < dim) :
    (called dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  have h := work_conditions dim D R M bits N a control scratch w offset site record cmap
    hw hdata hc hs hcontrol hscratch hcs hfc hanc hrec hfit
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  refine ⟨?_, h, ?_⟩
  · clear h
    qppm_solve_closed [context, parameters]
  · clear h
    qppm_prepare_closed [context, parameters]
    all_goals omega

theorem error_zero (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    ((called dim D R M cmap).bounds env).error = 0 :=
  (called dim D R M cmap).error_zero (by qppm_kernel_rfl) env

#verify_clean work_conditions
#verify_clean conditions
#verify_clean error_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular
