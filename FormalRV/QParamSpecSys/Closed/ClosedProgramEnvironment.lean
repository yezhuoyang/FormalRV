import FormalRV.QParamSpecSys.Closed.ClosedEnvironmentResources
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Small environment equalities for saved closed traces. Prove identity transport
with an abstract trace once, so callers do not simplify a concrete long run. -/
namespace FormalRV.QParamSpecSys.ClosedProgramEnvironment
open FormalRV.System.SysProg Materialize
set_option autoImplicit false

theorem protocol (timing : SysParams) (left right : String → Nat) (ops : List SysOp)
    (closed : ops.all (opClosed []) = true) (state : Protocol.State) :
    Protocol.run timing right ops state = Protocol.run timing left ops state := by
  have moved := IdentityTransport.protocol_run OperandNormalization.identity timing
    (ClosedOperationEnvironment.images left right ops closed) state
  have identityProtocol : IdentityTransport.protocol OperandNormalization.identity = id :=
    funext OperandNormalization.protocol
  simpa only [identityProtocol, id_eq, Option.map_id] using moved

theorem completion (timing : SysParams) (left right : String → Nat) (ops : List SysOp)
    (closed : ops.all (opClosed []) = true) :
    TextResourceAudit.completionNs timing right ops = TextResourceAudit.completionNs timing left ops := by
  have windows := ClosedEnvironmentResources.windows left right timing ops closed
  apply Nat.le_antisymm
  · apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
    rw [windows]
    exact (TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _)
  · apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
    rw [← windows]
    exact (TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _)

#verify_clean protocol
#verify_clean completion
end FormalRV.QParamSpecSys.ClosedProgramEnvironment
