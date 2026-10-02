import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractSuffixAdmission

/-! All generated conditions for both retained call levels of multiplication subtraction. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

attribute [local irreducible] prepFirst middle prepLast

theorem conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hdata : offset + 2 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 2 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch)
    (hcs : control ≠ scratch) (hfc : control ≠ 1)
    (hanc : D + site + 708 * bits + 21 ≤ R)
    (hrec : R + record + 2124 * bits + 63 ≤ M) (hfit : M < dim) :
    (called dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  have hp := prefix_conditions dim D R M bits N a control scratch w offset site record cmap
    hdata hc hcontrol hfc (by omega) (by omega) hfit
  have hm := middle_conditions dim D R M bits N a control scratch w offset site record cmap
    hdata hc hs hcontrol hscratch hcs (by omega) (by omega) hfit
  have ht := suffix_conditions dim D R M bits N a control scratch w offset site record cmap
    hdata hc hcontrol hfc hanc hrec hfit
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide, ?_⟩
  change (prepFirst dim D R M cmap).conditions _ ∧
    ((middle dim D R M cmap).conditions _ ∧ (prepLast dim D R M cmap).conditions _ ∧
      (middle dim D R M cmap).hi _ = (prepLast dim D R M cmap).lo _) ∧
    (prepFirst dim D R M cmap).hi _ = (middle dim D R M cmap).lo _
  refine ⟨hp, ⟨hm, ht, ?_⟩, ?_⟩
  all_goals clear hp hm ht
  all_goals qppm_prepare_closed [context, parameters]
  all_goals omega

#verify_clean conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract
