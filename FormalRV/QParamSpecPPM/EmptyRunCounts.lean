import FormalRV.QParamSpecPPM.ScopedRunAllocation
import FormalRV.QParamSpecPPM.RunCertificateProducer
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Closed allocation counts for empty guarded branches, before scalar arithmetic. -/

namespace FormalRV.QParamSpecPPM.ScopedRunAllocation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

theorem empty_preparations :
    (List.map ScopedPrimitiveRotation.preparationCount
      (RotMerge.mergeCliffords (RunCertificateProducer.distinct Circ.skip)
        (RunCertificateProducer.rotations Circ.skip))).sum = 0 := by
  qppm_kernel_rfl

#verify_clean empty_preparations

end FormalRV.QParamSpecPPM.ScopedRunAllocation
