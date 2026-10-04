import FormalRV.QParamSpecSys.SourceAssembly.ClosedOperationEnvironment
import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec

/-! Reuse a physical resource certificate for materialized closed instructions in the actual
caller environment. The trace, final ledger, machine, factory contracts and budget stay fixed;
all timing, protocol and service checks transport through canonical instruction images.
-/
namespace FormalRV.QParamSpecSys.ClosedEnvironmentResources
open FormalRV.System.SysProg Materialize ClosedOperationEnvironment
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable (left right : String → Nat)

theorem supported (op : SysOp) (closed : opClosed [] op = true) :
    VerifiedResources.supported right op = VerifiedResources.supported left op := by
  have keys := (image left right op closed).qubits
  have payloads := (image left right op closed).payloads
  simp only [OperandNormalization.qubit_fn, List.map_id] at keys
  cases kind : op.kind <;> simp only [VerifiedResources.supported, kind, keys]
  simp only [kind, kindExprs, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at payloads
  rw [payloads.2]

theorem timed (timing : SysParams) (op : SysOp) (closed : opClosed [] op = true) :
    MachineContract.timed timing right op = MachineContract.timed timing left op := by
  have hold := (image left right op closed).hold timing
  have payloads := (image left right op closed).payloads
  unfold MachineContract.timed
  cases kind : op.kind <;> simp only [kind] at hold ⊢ <;> simp only [hold]
  simp only [kind, kindExprs, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at payloads
  rw [payloads.2]

theorem windows (timing : SysParams) (ops : List SysOp)
    (closed : ops.all (opClosed []) = true) :
    MachineContract.traceWindows timing right ops =
      MachineContract.traceWindows timing left ops := by
  unfold MachineContract.traceWindows
  apply List.map_congr_left
  intro op member
  have moved := image left right op (List.all_eq_true.mp closed op member)
  rw [moved.start, moved.hold timing]

theorem capacity (timing : SysParams) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (peak : Nat) (ops : List SysOp)
    (closed : ops.all (opClosed []) = true) :
    MachineContract.check timing right supply peak ops (VerifiedResources.factoryDemand factories) =
      MachineContract.check timing left supply peak ops
        (VerifiedResources.factoryDemand factories) := by
  have timedEqual : ops.all (MachineContract.timed timing right) =
      ops.all (MachineContract.timed timing left) := by
    induction ops with
    | nil => rfl
    | cons op rest ih =>
        simp only [List.all_cons, Bool.and_eq_true] at closed
        simp only [List.all_cons, timed left right timing op closed.1, ih closed.2]
  simp only [MachineContract.check, timedEqual,
    IdentityTransport.service_peak OperandNormalization.identity timing factories
      (images left right ops closed)]

def certificate {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {width : Nat} {program : SysProg}
    (saved : VerifiedResources.Certificate timing left supply factories width program)
    (closed : saved.ops.all (opClosed []) = true) :
    VerifiedResources.Certificate timing right supply factories width program where
  ops := saved.ops
  exactTrace := saved.exactTrace
  supportedTrace := by
    apply List.all_eq_true.mpr
    intro op member
    rw [supported left right op (List.all_eq_true.mp closed op member)]
    exact List.all_eq_true.mp saved.supportedTrace op member
  factoryContracts := by
    apply List.all_eq_true.mpr
    intro op member
    rw [IdentityTransport.factory_contract OperandNormalization.identity timing factories
      (image left right op (List.all_eq_true.mp closed op member))]
    exact List.all_eq_true.mp saved.factoryContracts op member
  ledger := saved.ledger
  lifetime := by
    have moved := IdentityTransport.memory_run OperandNormalization.identity timing
      (images left right saved.ops closed) (Lifetimes.initial (VerifiedResources.dataInputs width))
    simpa only [OperandNormalization.memory, saved.lifetime, Option.map_some] using moved
  protocol := by
    have moved := IdentityTransport.protocol_run OperandNormalization.identity timing
      (images left right saved.ops closed) (Protocol.initial [])
    have identityProtocol : IdentityTransport.protocol OperandNormalization.identity = id :=
      funext OperandNormalization.protocol
    simp only [OperandNormalization.protocol, identityProtocol, Option.map_id] at moved
    simpa [Protocol.check, saved.exactTrace, moved] using saved.protocol
  returned := saved.returned
  capacity := by
    rw [capacity left right timing supply factories saved.ledger.peak saved.ops closed]
    exact saved.capacity

theorem budget {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {width : Nat} {program : SysProg}
    (saved : VerifiedResources.Certificate timing left supply factories width program)
    (closed : saved.ops.all (opClosed []) = true) (bound : AuthoredResourceSpec.Budget) :
    bound.check (certificate left right saved closed) = bound.check saved := by
  change (decide (saved.ledger.peak ≤ bound.qubits) &&
    (MachineContract.traceWindows timing right saved.ops).all
      (fun window ↦ decide (window.2.1 ≤ bound.runtimeNs))) = _
  rw [windows left right timing saved.ops closed]
  rfl

#verify_clean supported
#verify_clean timed
#verify_clean windows
#verify_clean capacity
#verify_clean certificate
#verify_clean budget

end FormalRV.QParamSpecSys.ClosedEnvironmentResources
