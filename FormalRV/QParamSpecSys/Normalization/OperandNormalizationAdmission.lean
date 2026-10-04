import FormalRV.QParamSpecSys.Normalization.OperandNormalization
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Full physical admission obligations are unchanged by operand normalization. The existing
machine check still includes every service axis, explicit qubit peak and positive durations;
factory workspace/traffic and zero-duration release record restrictions are retained. -/
namespace FormalRV.QParamSpecSys.OperandNormalizationAdmission
open FormalRV.System.SysProg OperandNormalization
set_option autoImplicit false

theorem supported (env : String → Nat) (ops : List SysOp) :
    (ops.map (operation env)).all (VerifiedResources.supported env) =
      ops.all (VerifiedResources.supported env) := by
  simp only [List.all_map, Function.comp_def, operation, RegisterOffsetAdmission.supported]

theorem factories (timing : SysParams) (env : String → Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp) :
    (ops.map (operation env)).all (VerifiedResources.factoryFits timing env contracts) =
      ops.all (VerifiedResources.factoryFits timing env contracts) := by
  simp only [List.all_map, Function.comp_def, operation, RegisterOffsetAdmission.factory]

theorem timed (timing : SysParams) (env : String → Nat) (op : SysOp) :
    MachineContract.timed timing env (operation env op) = MachineContract.timed timing env op := by
  cases kind : op.kind <;>
    simp only [MachineContract.timed, operation, RegisterOffset.operation, kind, List.isEmpty_map]

theorem capacity (timing : SysParams) (env : String → Nat)
    (supply : MachineContract.Supply) (peak : Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp) :
    MachineContract.check timing env supply peak ops (VerifiedResources.factoryDemand contracts) =
      MachineContract.check timing env supply peak (ops.map (operation env))
        (VerifiedResources.factoryDemand contracts) := by
  simp only [MachineContract.check, List.all_map, Function.comp_def, timed]
  simp_rw [IdentityTransport.service_peak identity timing contracts (images env ops)]

theorem completion (timing : SysParams) (env : String → Nat) (ops : List SysOp) :
    TextResourceAudit.completionNs timing env ops =
      TextResourceAudit.completionNs timing env (ops.map (operation env)) := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simpa only [TextResourceAudit.completionNs, List.map_cons, operation, RegisterOffset.operation]
      using congrArg (max (op.startAt.toNs env + opHoldNsAt timing env op.kind)) ih

theorem memory_run (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Lifetimes.Ledger) : Lifetimes.run timing env ops before =
      Lifetimes.run timing env (ops.map (operation env)) before := by
  have equal := IdentityTransport.memory_run identity timing (images env ops) before
  have identityMemory : IdentityTransport.memory identity = id := funext memory
  simpa only [identityMemory, id_eq, Option.map_id] using equal

theorem protocol_run (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Protocol.State) : Protocol.run timing env ops before =
      Protocol.run timing env (ops.map (operation env)) before := by
  have equal := IdentityTransport.protocol_run identity timing (images env ops) before
  have identityProtocol : IdentityTransport.protocol identity = id := funext protocol
  simpa only [identityProtocol, id_eq, Option.map_id] using equal

#verify_clean supported
#verify_clean factories
#verify_clean timed
#verify_clean capacity
#verify_clean completion
#verify_clean memory_run
#verify_clean protocol_run
end FormalRV.QParamSpecSys.OperandNormalizationAdmission
