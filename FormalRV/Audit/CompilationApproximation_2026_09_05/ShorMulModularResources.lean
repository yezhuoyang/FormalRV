import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularConditions

/-! The branch drops local names, while site and record allocation both advance. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

attribute [local irreducible] ShorMultiplicationCtrlCompare.called

theorem record_names (dim D R M : Nat) (cmap : ToCirc.CMap) :
    (called dim D R M cmap).records.cmap = cmap := by
  qppm_kernel_rfl

theorem scope_exit (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) :
    (called dim D R M cmap).after.next.eval
      (parameters bits N a control scratch w offset site record) [] = site + 956 * bits + 63 := by
  have shape : (called dim D R M cmap).after.next =
      ScopedRunAllocation.finalBase (prior dim D R M cmap).after.next
        (ScopedCheckedRun.merged copySource) := by
    qppm_kernel_rfl
  rw [shape, ScopedRunAllocation.finalBase_eval]
  have hc : ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged copySource) = 21 := by
    qppm_kernel_rfl
  rw [hc]
  have h := ShorMultiplicationCtrlCompare.scope_exit
    dim D R M bits N a control scratch w offset site record cmap
  change (prior dim D R M cmap).after.next.eval
    (parameters bits N a control scratch w offset site record) [] = _ at h
  omega

theorem record_exit (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) :
    (called dim D R M cmap).records.base.eval
      (parameters bits N a control scratch w offset site record) [] =
        record + 2868 * bits + 189 := by
  change (prior dim D R M cmap).records.base.eval
    (parameters bits N a control scratch w offset site record) [] + 63 = _
  have h := ShorMultiplicationCtrlCompare.record_exit
    dim D R M bits N a control scratch w offset site record cmap
  change (prior dim D R M cmap).records.base.eval
    (parameters bits N a control scratch w offset site record) [] = _ at h
  omega

theorem lower_boundary (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) :
    (called dim D R M cmap).lo
      (parameters bits N a control scratch w offset site record) = R + record := by
  rfl

theorem upper_boundary (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) :
    (called dim D R M cmap).hi
      (parameters bits N a control scratch w offset site record) =
        R + record + 2868 * bits + 189 := by
  change R + (prior dim D R M cmap).records.base.eval
    (parameters bits N a control scratch w offset site record) [] + 63 = _
  have h := ShorMultiplicationCtrlCompare.record_exit
    dim D R M bits N a control scratch w offset site record cmap
  change (prior dim D R M cmap).records.base.eval
    (parameters bits N a control scratch w offset site record) [] = _ at h
  omega

#verify_clean record_names
#verify_clean scope_exit
#verify_clean record_exit
#verify_clean lower_boundary
#verify_clean upper_boundary

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular
