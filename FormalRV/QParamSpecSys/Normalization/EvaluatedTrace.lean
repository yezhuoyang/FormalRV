import FormalRV.QParamSpecSys.Normalization.PayloadNormalization

/-! Reuse a physical certificate when complete evaluated instructions agree in order.
All service axes, resource bounds and historical SSA use the existing canonical checks.
Equality here preserves opcode, operands, traffic, workspace, controls and start times. -/
namespace FormalRV.QParamSpecSys.EvaluatedTrace
open FormalRV.System.SysProg
set_option autoImplicit false

def operation (env : String → Nat) (op : SysOp) : SysOp :=
  PayloadNormalization.operation env (OperandNormalization.operation env op)

theorem mapped (env : String → Nat) (ops : List SysOp) :
    ops.map (operation env) = (ops.map (OperandNormalization.operation env)).map
      (PayloadNormalization.operation env) := by
  simp only [List.map_map, Function.comp_def, operation]
  rfl

theorem memory (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Lifetimes.Ledger) : Lifetimes.run timing env ops before =
      Lifetimes.run timing env (ops.map (operation env)) before := by
  rw [mapped, PayloadNormalization.memory_run, OperandNormalizationAdmission.memory_run]

theorem protocol (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Protocol.State) : Protocol.run timing env ops before =
      Protocol.run timing env (ops.map (operation env)) before := by
  rw [mapped, PayloadNormalization.protocol_run, OperandNormalizationAdmission.protocol_run]

theorem supported (env : String → Nat) (ops : List SysOp) :
    (ops.map (operation env)).all (VerifiedResources.supported env) =
      ops.all (VerifiedResources.supported env) := by
  rw [mapped]
  simp only [List.all_map, Function.comp_def, PayloadNormalization.supported]
  simpa only [List.all_map, Function.comp_def] using
    OperandNormalizationAdmission.supported env ops

theorem factories (timing : SysParams) (env : String → Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp) :
    (ops.map (operation env)).all (VerifiedResources.factoryFits timing env contracts) =
      ops.all (VerifiedResources.factoryFits timing env contracts) := by
  rw [mapped]
  simp only [List.all_map, Function.comp_def, PayloadNormalization.factory]
  simpa only [List.all_map, Function.comp_def] using
    OperandNormalizationAdmission.factories timing env contracts ops

theorem capacity (timing : SysParams) (env : String → Nat)
    (supply : MachineContract.Supply) (peak : Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (ops : List SysOp) :
    MachineContract.check timing env supply peak ops (VerifiedResources.factoryDemand contracts) =
      MachineContract.check timing env supply peak (ops.map (operation env))
        (VerifiedResources.factoryDemand contracts) := by
  rw [mapped, PayloadNormalization.capacity, OperandNormalizationAdmission.capacity]

theorem completion (timing : SysParams) (env : String → Nat) (ops : List SysOp) :
    TextResourceAudit.completionNs timing env ops =
      TextResourceAudit.completionNs timing env (ops.map (operation env)) := by
  rw [mapped, PayloadNormalization.completion, OperandNormalizationAdmission.completion]

theorem work (timing : SysParams) (env : String → Nat)
    (contracts : List VerifiedResources.FactoryFootprint) (axis : MachineContract.Axis)
    (ops : List SysOp) : ProgramResourceBounds.work timing env contracts axis ops =
      ProgramResourceBounds.work timing env contracts axis (ops.map (operation env)) := by
  rw [mapped, PayloadNormalization.work, OperandNormalization.work]

theorem ssa (env : String → Nat) (ops : List SysOp) :
    WholeTraceSSA.check env (ops.map (operation env)) = true ↔
      WholeTraceSSA.check env ops = true := by
  rw [mapped, PayloadNormalization.ssa]
  exact ⟨OperandNormalization.ssa, RegisterOffset.ssa (fun _ ↦ 0) (fun _ ↦ 0)⟩

variable {timing : SysParams} {env : String → Nat} {supply : MachineContract.Supply}
  {contracts : List VerifiedResources.FactoryFootprint} {width : Nat} {program : SysProg}

/-- The original proof supplies every admission obligation; no interpreter is run again. -/
def transport (original : VerifiedResources.Certificate timing env supply contracts width program)
    (sources : List SysOp) (same : sources.map (operation env) = original.ops.map (operation env)) :
    VerifiedResources.Certificate timing env supply contracts width
      (Materialize.asProgram sources) :=
  { ops := sources
    exactTrace := Materialize.flatten_asProgram sources
    supportedTrace := by
      rw [← supported env sources, same, supported]; exact original.supportedTrace
    factoryContracts := by
      rw [← factories timing env contracts sources, same, factories]
      exact original.factoryContracts
    ledger := original.ledger
    lifetime := by
      rw [memory timing env sources, same, ← memory]; exact original.lifetime
    protocol := by
      have equal : Protocol.run timing env sources (Protocol.initial []) =
          Protocol.run timing env original.ops (Protocol.initial []) := by
        rw [protocol timing env sources, same, ← protocol]
      have accepted := original.protocol
      simp only [Protocol.check, original.exactTrace] at accepted
      simp only [Protocol.check, Materialize.flatten_asProgram]
      change ((Protocol.run timing env sources (Protocol.initial [])).bind
        (fun final ↦ if Protocol.complete final then some final else none)).isSome = true
      rw [equal]
      exact accepted
    returned := original.returned
    capacity := by
      rw [capacity timing env supply original.ledger.peak contracts sources, same, ← capacity]
      exact original.capacity }

theorem transport_budget
    (original : VerifiedResources.Certificate timing env supply contracts width program)
    (sources : List SysOp) (same : sources.map (operation env) = original.ops.map (operation env))
    (budget : AuthoredResourceSpec.Budget) (accepted : budget.check original = true) :
    budget.check (transport original sources same) = true := by
  have bound := budget.sound original accepted
  have finishes :=
    (TextResourceAudit.completion_le_iff timing env original.ops budget.runtimeNs).mpr bound.2
  have equal : TextResourceAudit.completionNs timing env sources =
      TextResourceAudit.completionNs timing env original.ops := by
    rw [completion timing env sources, same, ← completion]
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  exact ⟨bound.1, (TextResourceAudit.completion_le_iff timing env sources budget.runtimeNs).mp
    (equal ▸ finishes)⟩

theorem transport_ssa (sources targets : List SysOp)
    (same : sources.map (operation env) = targets.map (operation env))
    (accepted : WholeTraceSSA.check env targets = true) :
    WholeTraceSSA.check env sources = true := by
  apply (ssa env sources).mp
  rw [same]
  exact (ssa env targets).mpr accepted

#verify_clean mapped
#verify_clean memory
#verify_clean protocol
#verify_clean supported
#verify_clean factories
#verify_clean capacity
#verify_clean completion
#verify_clean work
#verify_clean ssa
#verify_clean transport
#verify_clean transport_budget
#verify_clean transport_ssa
end FormalRV.QParamSpecSys.EvaluatedTrace
