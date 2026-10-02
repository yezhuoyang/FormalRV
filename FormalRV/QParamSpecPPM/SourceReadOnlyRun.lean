import FormalRV.QParamSpecPPM.CheckedRunFreshness
import FormalRV.QParamSpecPPM.ScopedProductionCore
import FormalRV.QParamSpecPPM.ClassicalRead

/-! A retained-record condition can reuse the source run checker. This avoids expanding
the source interpreter while proving a record is untouched by a coherent cleanup run. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SourceReadOnlyRun

open FormalRV.Framework FormalRV.Shor.Program.GateLang

/-- Source syntax and operand bounds suffice; no target or source channel equation is input. -/
theorem checked (gs : GadgetEnv) (sf : Nat) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (off r : Nat) (c : Circ)
    (hr : r ≤ dim)
    (hf : FormalRV.QParam.depth c ≤ sf)
    (hc : RunCertificateProducer.check r env ae off c = true) :
    ClassicalRead.ReadOnly r (ScopedProductionCore.sourceCommand gs sf ae dim env off c) := by
  obtain ⟨T, hcert, ht, _⟩ :=
    RunCertificateProducer.produce_uniform dim env ae off c gs sf hf
      (CheckedRunFreshness.check_mono hr hc)
  rw [ScopedProductionCore.source_eq ht]
  exact ClassicalRead.ReadOnly.of_fresh
    (CheckedRunFreshness.source_fresh hc T hcert.source_denote r le_rfl)

#verify_clean checked

end FormalRV.QParamSpecPPM.SourceReadOnlyRun
