import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec
import FormalRV.QParamSpecSys.Core.BoundsProofs

/-!
# Whole-program budget and scheduling bounds

This module proves whole-program budget and scheduling bounds over the strict resource certificate. The
service-area argument reuses `BoundsProofs.sum_indicator` with precisely the weights and windows used by
`MachineContract` (`work`, `work_eq_integral`, `work_le_capacity_time`, `data_qubit_floor`). Retiming
preserves every instruction field except its start (`withoutStart`, `SameInstructions`,
`work_invariant`, `every_schedule_work_floor`, `every_schedule_operation_floor`). The `Certificate`
structure gives `upper_bounds` and `all_machine_services`. These are resource theorems; an OCaml or QEC
semantic compilation equation is a separate premise.
-/

namespace FormalRV.QParamSpecSys.ProgramResourceBounds

open FormalRV.System.SysProg FormalRV.QParamSys.Parser
open VerifiedResources AuthoredResourceSpec

def work (timing : SysParams) (env : String → Nat) (factories : List FactoryFootprint)
    (axis : MachineContract.Axis) (ops : List SysOp) : Nat :=
  (ops.map fun op ↦ MachineContract.weight timing env axis op (factoryDemand factories) *
    opHoldNsAt timing env op.kind).sum

private theorem load_cons (timing : SysParams) (env : String → Nat) (weight : SysOp → Nat)
    (op : SysOp) (ops : List SysOp) (time : Nat) :
    Laws.loadAt weight (MachineContract.traceWindows timing env (op :: ops)) time =
      (if op.startAt.toNs env ≤ time ∧
        time < op.startAt.toNs env + opHoldNsAt timing env op.kind then weight op else 0) +
      Laws.loadAt weight (MachineContract.traceWindows timing env ops) time := by
  by_cases h : op.startAt.toNs env ≤ time ∧
      time < op.startAt.toNs env + opHoldNsAt timing env op.kind
  · simp [Laws.loadAt, MachineContract.traceWindows, Laws.covers, h]
  · simp [Laws.loadAt, MachineContract.traceWindows, Laws.covers, h]

theorem work_eq_integral (timing : SysParams) (env : String → Nat)
    (factories : List FactoryFootprint) (axis : MachineContract.Axis) (ops : List SysOp)
    (finish : Nat) (ends : ∀ op ∈ ops,
      op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish) :
    work timing env factories axis ops = ∑ t ∈ Finset.range finish,
      Laws.loadAt (fun op ↦ MachineContract.weight timing env axis op (factoryDemand factories))
        (MachineContract.traceWindows timing env ops) t := by
  induction ops with
  | nil => simp [work, MachineContract.traceWindows, Laws.loadAt]
  | cons op ops ih =>
    simp only [load_cons, Finset.sum_add_distrib]
    rw [BoundsProofs.sum_indicator finish _ _ _ (ends op (by simp)),
      ← ih (fun x hx ↦ ends x (by simp [hx]))]
    simp [work]

/-- Total service work fits inside capacity times completion, for every legal timing. -/
theorem work_le_capacity_time {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : VerifiedResources.Certificate timing env supply factories dataWidth program)
    (axis : MachineContract.Axis) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing env certificate.ops,
      window.2.1 ≤ finish) :
    work timing env factories axis certificate.ops ≤
      MachineContract.capacity supply axis * finish := by
  rw [work_eq_integral timing env factories axis certificate.ops finish
    (fun op hop ↦ ends _ (List.mem_map.mpr ⟨op, hop, rfl⟩))]
  calc
    _ ≤ ∑ _t ∈ Finset.range finish, MachineContract.capacity supply axis := by
      apply Finset.sum_le_sum
      intro t _
      exact VerifiedResources.services_fit certificate axis t
    _ = _ := by simp [Nat.mul_comm]

/-- Initial data storage is needed in every legal execution, independent of scheduling. -/
theorem data_qubit_floor {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : VerifiedResources.Certificate timing env supply factories dataWidth program) :
    dataWidth ≤ certificate.ledger.peak := by
  simpa [Lifetimes.initial, dataInputs] using! Lifetimes.run_peak_mono certificate.lifetime

def withoutStart (op : SysOp) : SysOp := { op with startAt := ⟨.lit 0, .ns⟩ }

/-- Reordering and retiming preserve multiplicities and every non-time instruction field. -/
def SameInstructions (original candidate : List SysOp) : Prop :=
  (candidate.map withoutStart).Perm (original.map withoutStart)

theorem work_invariant (timing : SysParams) (env : String → Nat)
    (factories : List FactoryFootprint) (axis : MachineContract.Axis)
    {original candidate : List SysOp} (same : SameInstructions original candidate) :
    work timing env factories axis candidate = work timing env factories axis original := by
  have equal := (same.map (fun op ↦
    MachineContract.weight timing env axis op (factoryDemand factories) *
      opHoldNsAt timing env op.kind)).sum_eq
  simpa [work, List.map_map, withoutStart, MachineContract.weight, factoryDemand] using! equal

/-- A lower-bound claim quantifies over independently certified schedules, not just the emitter. -/
theorem every_schedule_work_floor {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List FactoryFootprint}
    {dataWidth : Nat} {program : SysProg} (original : List SysOp)
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth program)
    (same : SameInstructions original candidate.ops) (axis : MachineContract.Axis) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing env candidate.ops,
      window.2.1 ≤ finish) :
    work timing env factories axis original ≤ MachineContract.capacity supply axis * finish := by
  rw [← work_invariant timing env factories axis same]
  exact work_le_capacity_time candidate axis finish ends

/-- Even a primitive with zero shared-service weight takes its declared positive time.
This gives a useful floor for frame-only programs without inventing a new service charge. -/
theorem every_schedule_operation_floor {timing : SysParams} {env : String → Nat}
    {original candidate : List SysOp} (same : SameInstructions original candidate)
    (finish : Nat) (ends : ∀ window ∈ MachineContract.traceWindows timing env candidate,
      window.2.1 ≤ finish) (op : SysOp) (member : op ∈ original) :
    opHoldNsAt timing env op.kind ≤ finish := by
  have holds : (candidate.map fun o ↦ opHoldNsAt timing env o.kind).Perm
      (original.map fun o ↦ opHoldNsAt timing env o.kind) := by
    simpa [List.map_map, withoutStart] using!
      same.map (fun o ↦ opHoldNsAt timing env o.kind)
  have found := holds.mem_iff.mpr (List.mem_map.mpr ⟨op, member, rfl⟩)
  obtain ⟨other, inCandidate, equal⟩ := List.mem_map.mp found
  have bound := ends _ (List.mem_map.mpr ⟨other, inCandidate, rfl⟩)
  change other.startAt.toNs env + opHoldNsAt timing env other.kind ≤ finish at bound
  omega

/-- One wrapper binds actual source expansion, full admission, and the authored machine/budget. -/
structure Certificate (machineFields specFields : List (String × Nat)) (file : SysFile) where
  timing : SysParams
  supply : MachineContract.Supply
  factories : List FactoryFootprint
  budget : Budget
  machine : machineBinds machineFields file timing supply = true
  factorySpecs : ∀ factory ∈ factories, readFactory specFields factory.state = some factory
  budgetSpec : readBudget specFields = some budget
  execution : StructuredResources.FileCertificate timing supply factories file
  accepted : budget.check execution.region = true

theorem upper_bounds {machineFields specFields : List (String × Nat)} {file : SysFile}
    (certificate : Certificate machineFields specFields file) :
    certificate.execution.region.ledger.peak ≤ certificate.budget.qubits ∧
      ∀ window ∈ MachineContract.traceWindows certificate.timing file.env
        certificate.execution.region.ops, window.2.1 ≤ certificate.budget.runtimeNs :=
  certificate.budget.sound certificate.execution.region certificate.accepted

theorem all_machine_services {machineFields specFields : List (String × Nat)} {file : SysFile}
    (certificate : Certificate machineFields specFields file)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight certificate.timing file.env axis
      (extra := factoryDemand certificate.factories))
      (MachineContract.traceWindows certificate.timing file.env certificate.execution.ops) time ≤
        MachineContract.capacity certificate.supply axis :=
  StructuredResources.services_fit certificate.execution axis time

#verify_clean work_eq_integral
#verify_clean work_le_capacity_time
#verify_clean data_qubit_floor
#verify_clean work_invariant
#verify_clean every_schedule_work_floor
#verify_clean every_schedule_operation_floor
#verify_clean upper_bounds
#verify_clean all_machine_services

end FormalRV.QParamSpecSys.ProgramResourceBounds
