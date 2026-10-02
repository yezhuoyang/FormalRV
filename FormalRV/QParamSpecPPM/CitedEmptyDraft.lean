import FormalRV.QParamSpecPPM.CitedCallDraft
import FormalRV.QParamSpecPPM.KernelSyntax

/-! An empty retained-call branch preserves its exact incoming scope and record cursor. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedCallDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ContextualAllocation CitedCallSemantics
open ProductionDraft (Context)

def skip (ctx : Context) (sf tf : Nat) (scope : Scope) (records : Cursor) (off : GExpr) :
    Draft ctx (sf + 1) (tf + 1) scope records off .skip .nop :=
  ofLocal scope (ProductionDraft.skip ctx sf records off scope.next)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean skip

end FormalRV.QParamSpecPPM.CitedCallDraft
