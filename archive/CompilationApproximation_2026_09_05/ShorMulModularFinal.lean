import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareResources
import FormalRV.QParamSpecPPM.CitedContractiveForward

/-! Final flag copy at the actual multiplication modular-addition entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)

noncomputable def prior (dim D R M : Nat) (cmap : ToCirc.CMap) :=
  ShorMultiplicationCtrlCompare.called dim D R M cmap

def copySource : Circ :=
  .CCX (.var "__cw") ShorMultiplicationMasked.operands.mask (.lit 1)

def copyTarget : QParamPPMAST :=
  ShorModular.copyTarget.substE (ShorModAdd.caller.params.zip ShorMultiplication.addArgs)

noncomputable def copyNative (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedCallDraft.Draft (context dim D R M) 25 139
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      copySource copyTarget :=
  (CitedCallFrontend.localDraft (context dim D R M) 25 139
    (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
    copySource copyTarget).get (by qppm_kernel_rfl)

noncomputable def copyFlag (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 25 139
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      copySource copyTarget :=
  CitedContractiveForward.runAt (context dim D R M) 25 139
    (prior dim D R M cmap).after (copyNative dim D R M cmap).after
    (prior dim D R M cmap).records (.var "offset") (prior dim D R M cmap).after.next
    copySource copyTarget (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem copy_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (copyFlag dim D R M cmap).bounds env = ScopedProductionCore.Bounds.exact := rfl

theorem copy_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D) (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hfc : control ≠ 1) (hanc : D + site + 956 * bits + 63 ≤ R)
    (hrec : R + record + 2868 * bits + 189 ≤ M) (hfit : M < dim) :
    (copyFlag dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  have ha := ShorMultiplicationCtrlCompare.scope_exit
    dim D R M bits N a control scratch w offset site record cmap
  have hr := ShorMultiplicationCtrlCompare.record_exit
    dim D R M bits N a control scratch w offset site record cmap
  change (prior dim D R M cmap).after.next.eval
    (parameters bits N a control scratch w offset site record) [] = _ at ha
  change (prior dim D R M cmap).records.base.eval
    (parameters bits N a control scratch w offset site record) [] = _ at hr
  change FormalRV.QParam.depth copySource ≤ 25 ∧
    RunCertificateProducer.check D
      (parameters bits N a control scratch w offset site record) [] offset copySource = true ∧
    ScopedCheckedRunIntervals.backendCheck copySource = true ∧
    D ≤ D + (prior dim D R M cmap).after.next.eval
      (parameters bits N a control scratch w offset site record) [] ∧
    D + (prior dim D R M cmap).after.next.eval
      (parameters bits N a control scratch w offset site record) [] + 21 ≤
      R + (prior dim D R M cmap).records.base.eval
        (parameters bits N a control scratch w offset site record) [] ∧
    R + (prior dim D R M cmap).records.base.eval
      (parameters bits N a control scratch w offset site record) [] + 63 ≤ M ∧
    M = M ∧ M < dim
  rw [ha, hr]
  clear ha hr
  qppm_prepare_closed [context, parameters, copySource, ShorMultiplicationMasked.operands]
  all_goals omega

theorem previous_boundary (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) :
    (prior dim D R M cmap).hi (parameters bits N a control scratch w offset site record) =
      (copyFlag dim D R M cmap).lo
        (parameters bits N a control scratch w offset site record) := by
  change (ShorMultiplicationCtrlCompare.called dim D R M cmap).hi
      (parameters bits N a control scratch w offset site record) =
    R + (ShorMultiplicationCtrlCompare.called dim D R M cmap).records.base.eval
      (parameters bits N a control scratch w offset site record) []
  rw [ShorMultiplicationCtrlCompare.upper_boundary,
    ShorMultiplicationCtrlCompare.record_exit]
  omega

theorem actual_copy_pin :
    ShorModular.copySource.substE
      (ShorModAdd.caller.params.zip ShorMultiplication.addArgs) = copySource := by
  qppm_kernel_rfl

#verify_clean copyFlag
#verify_clean copy_bounds_exact
#verify_clean copy_conditions
#verify_clean previous_boundary
#verify_clean actual_copy_pin

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular
