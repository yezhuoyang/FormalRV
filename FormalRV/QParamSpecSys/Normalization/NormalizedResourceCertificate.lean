import FormalRV.QParamSpecSys.Normalization.PayloadNormalization

/-! Restore the exact arithmetic-retaining source trace from a proved normalized physical
trace. Only proof fields are transported; the saved final ledger is reused directly. -/
namespace FormalRV.QParamSpecSys.NormalizedResourceCertificate
open FormalRV.System.SysProg
set_option autoImplicit false

def operations (env : String → Nat) (ops : List SysOp) :=
  (ops.map (OperandNormalization.operation env)).map (PayloadNormalization.operation env)

theorem memory (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Lifetimes.Ledger) :
    Lifetimes.run timing env ops before = Lifetimes.run timing env (operations env ops) before := by
  rw [operations, PayloadNormalization.memory_run, OperandNormalizationAdmission.memory_run]

theorem protocol (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Protocol.State) :
    Protocol.run timing env ops before = Protocol.run timing env (operations env ops) before := by
  rw [operations, PayloadNormalization.protocol_run, OperandNormalizationAdmission.protocol_run]

theorem supported (env : String → Nat) (ops : List SysOp) :
    ops.all (VerifiedResources.supported env) =
      (operations env ops).all (VerifiedResources.supported env) := by
  simp only [operations, List.all_map, Function.comp_def, PayloadNormalization.supported,
    OperandNormalization.operation, RegisterOffsetAdmission.supported]

theorem factories (timing : SysParams) (env : String → Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp) :
    ops.all (VerifiedResources.factoryFits timing env contracts) =
      (operations env ops).all (VerifiedResources.factoryFits timing env contracts) := by
  simp only [operations, List.all_map, Function.comp_def, PayloadNormalization.factory,
    OperandNormalization.operation, RegisterOffsetAdmission.factory]

theorem capacity (timing : SysParams) (env : String → Nat)
    (supply : MachineContract.Supply) (peak : Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp) :
    MachineContract.check timing env supply peak ops (VerifiedResources.factoryDemand contracts) =
      MachineContract.check timing env supply peak (operations env ops)
        (VerifiedResources.factoryDemand contracts) := by
  rw [operations, PayloadNormalization.capacity, OperandNormalizationAdmission.capacity]

theorem completion (timing : SysParams) (env : String → Nat) (ops : List SysOp) :
    TextResourceAudit.completionNs timing env ops =
      TextResourceAudit.completionNs timing env (operations env ops) := by
  rw [operations, PayloadNormalization.completion, OperandNormalizationAdmission.completion]

theorem work (timing : SysParams) (env : String → Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp)
    (axis : MachineContract.Axis) : ProgramResourceBounds.work timing env contracts axis ops =
      ProgramResourceBounds.work timing env contracts axis (operations env ops) := by
  rw [operations, PayloadNormalization.work, OperandNormalization.work]

theorem ssa {env : String → Nat} {ops : List SysOp}
    (accepted : WholeTraceSSA.check env (operations env ops) = true) :
    WholeTraceSSA.check env ops = true := by
  rw [operations, PayloadNormalization.ssa] at accepted
  exact OperandNormalization.ssa accepted

def restore {timing : SysParams} {env : String → Nat} {supply : MachineContract.Supply}
    {contracts : List VerifiedResources.FactoryFootprint} {width : Nat} {body : SysProg}
    (saved : VerifiedResources.Certificate timing env supply contracts width body)
    (actual : List SysOp) (exactOps : operations env actual = saved.ops) :
    VerifiedResources.Certificate timing env supply contracts width (Materialize.asProgram actual) where
  ops := actual
  exactTrace := Materialize.flatten_asProgram actual
  supportedTrace := by rw [supported, exactOps]; exact saved.supportedTrace
  factoryContracts := by rw [factories, exactOps]; exact saved.factoryContracts
  ledger := saved.ledger
  lifetime := by rw [memory, exactOps]; exact saved.lifetime
  protocol := by
    have accepted := saved.protocol
    unfold Protocol.check at accepted ⊢
    rw [Materialize.flatten_asProgram]
    rw [saved.exactTrace] at accepted
    change ((Protocol.run timing env actual (Protocol.initial [])).bind
      (fun final ↦ if Protocol.complete final then some final else none)).isSome = true
    change ((Protocol.run timing env saved.ops (Protocol.initial [])).bind
      (fun final ↦ if Protocol.complete final then some final else none)).isSome = true at accepted
    rw [protocol, exactOps]
    exact accepted
  returned := saved.returned
  capacity := by rw [capacity, exactOps]; exact saved.capacity

theorem budget {timing : SysParams} {env : String → Nat} {supply : MachineContract.Supply}
    {contracts : List VerifiedResources.FactoryFootprint} {width : Nat} {body : SysProg}
    (saved : VerifiedResources.Certificate timing env supply contracts width body)
    (actual : List SysOp) (exactOps : operations env actual = saved.ops)
    (bound : AuthoredResourceSpec.Budget) (accepted : bound.check saved = true) :
    bound.check (restore saved actual exactOps) = true := by
  obtain ⟨peak, time⟩ := bound.sound saved accepted
  have finish := (TextResourceAudit.completion_le_iff _ _ _ _).mpr time
  have restored : TextResourceAudit.completionNs timing env actual ≤ bound.runtimeNs := by
    rw [completion, exactOps]
    exact finish
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  exact ⟨peak, (TextResourceAudit.completion_le_iff _ _ _ _).mp restored⟩

#verify_clean memory
#verify_clean protocol
#verify_clean supported
#verify_clean factories
#verify_clean capacity
#verify_clean completion
#verify_clean work
#verify_clean ssa
#verify_clean restore
#verify_clean budget
end FormalRV.QParamSpecSys.NormalizedResourceCertificate
