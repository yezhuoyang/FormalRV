import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationMasked

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorControlledCarry (Kind)


theorem check_transport (kind : Kind) (D bits N a control scratch w k : Nat) :
    RunCertificateProducer.check D
        (("k", k) :: ("w", w) ::
          ShorMultiplicationMasked.parameters bits N a control scratch 0 0 0 0) [] 0
        (body kind) =
      RunCertificateProducer.check D
        (("k", k) :: ShorMultiplicationMasked.parameters bits N a control scratch w 0
          ((956 * bits + 63) * w) ((2868 * bits + 189) * w)) [] 0 (body kind) := by
  cases kind <;> qppm_kernel_rfl

theorem skip_check (D off : Nat) (env : VarEnv) (ae : ArrEnv) :
    RunCertificateProducer.check D env ae off .skip = true := rfl

#verify_clean check_transport
#verify_clean skip_check
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry


