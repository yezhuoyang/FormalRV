import FormalRV.QParamSpecSys.Relocation.RegisterOffsetAdmission
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport

/-! A checked bridge between retained closed arithmetic and evaluated physical operands.
The normalization uses the existing zero-offset register transform. Execution, resource work
and SSA transfer in both directions through the original instruction-image relation. -/
namespace FormalRV.QParamSpecSys.OperandNormalization
open FormalRV.System.SysProg IdentityTransport
set_option autoImplicit false

def identity := RegisterOffset.frameRenaming (fun _ ↦ 0) (fun _ ↦ 0)
def operation (env : String → Nat) := RegisterOffset.operation env (fun _ ↦ 0) (fun _ ↦ 0)

theorem qubit (key : Lifetimes.Key) : identity.qubit key = key := by cases key; rfl
theorem classical (key : Protocol.RecordKey) : identity.classical key = key := by cases key; rfl
theorem qubit_fn : identity.qubit = id := by funext key; exact qubit key
theorem classical_fn : identity.classical = id := by funext key; exact classical key

theorem memory (state : Lifetimes.Ledger) : IdentityTransport.memory identity state = state := by
  have leases : IdentityTransport.lease identity = id := by
    funext item
    cases item
    simp [IdentityTransport.lease, qubit]
  cases state
  simp [IdentityTransport.memory, leases]

theorem protocol (state : Protocol.State) : IdentityTransport.protocol identity state = state := by
  have records : IdentityTransport.record identity = id := by
    funext item
    cases item
    simp [IdentityTransport.record, classical]
  have routes : IdentityTransport.route identity = id := by
    funext item
    cases item
    simp [IdentityTransport.route, qubit_fn]
  cases state
  simp [IdentityTransport.protocol, records, routes]

theorem symmetric {env : String → Nat} {left right : SysOp}
    (image : OpImage identity env env left right) : OpImage identity env env right left := by
  refine ⟨image.kind.symm, rfl, image.start.symm, image.adaptive.symm, ?_, ?_, ?_, ?_,
    image.shape.symm, image.sitesValid.symm, ?_, ?_, image.readsValid.symm, image.writesValid.symm⟩
  · simpa only [qubit_fn, List.map_id] using image.qubits.symm
  · simpa only [qubit_fn, List.map_id] using image.allocation.symm
  · simpa only [qubit_fn, List.map_id] using image.release.symm
  · simpa only [qubit_fn, List.map_id] using image.work.symm
  · simpa only [classical_fn, List.map_id] using image.reads.symm
  · simpa only [classical_fn, List.map_id] using image.writes.symm

theorem forward (env : String → Nat) (op : SysOp) : OpImage identity env env op (operation env op) :=
  RegisterOffset.image env (fun _ ↦ 0) (fun _ ↦ 0) op

theorem backward (env : String → Nat) (op : SysOp) : OpImage identity env env (operation env op) op :=
  symmetric (forward env op)

theorem images (env : String → Nat) (ops : List SysOp) :
    List.Forall₂ (OpImage identity env env) (ops.map (operation env)) ops := by
  induction ops with
  | nil => exact .nil
  | cons op rest ih => exact .cons (backward env op) ih

/-- Arithmetic syntax is retained in the target program and the source proof is not changed. -/
def execution {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before : Lifetimes.Ledger} {ports : Protocol.State} {bound : Nat}
    (certificate : ExecutionComposition.Certificate timing env (ops.map (operation env))
      before ports bound) : ExecutionComposition.Certificate timing env ops before ports bound := by
  have result := IdentityTransport.execution identity (images env ops) certificate
  rw [memory, protocol] at result
  exact result

theorem work (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : MachineContract.Axis)
    (ops : List SysOp) :
    ProgramResourceBounds.work timing env factories axis ops =
      ProgramResourceBounds.work timing env factories axis (ops.map (operation env)) :=
  ServiceWorkTransport.image (images env ops) axis

theorem ssa {env : String → Nat} {ops : List SysOp}
    (accepted : WholeTraceSSA.check env (ops.map (operation env)) = true) :
    WholeTraceSSA.check env ops = true := WholeTraceSSA.transported_checked (images env ops) accepted

#verify_clean memory
#verify_clean protocol
#verify_clean symmetric
#verify_clean forward
#verify_clean backward
#verify_clean images
#verify_clean execution
#verify_clean work
#verify_clean ssa
end FormalRV.QParamSpecSys.OperandNormalization
