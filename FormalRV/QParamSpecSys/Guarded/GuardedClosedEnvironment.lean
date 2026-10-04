import FormalRV.QParamSpecSys.Guarded.GuardedCallInterface
import FormalRV.QParamSpecSys.Closed.ClosedEnvironmentResources

/-! Reuse a saved guarded implementation under the actual caller's global environment.
Every materialized instruction must be closed. Canonical identity-image theorems then preserve
its physical/protocol execution, complete footprint, service envelope and exact return state.
Source event scopes are retained; this does not rebind unevaluated source parameters.
-/
namespace FormalRV.QParamSpecSys.GuardedClosedEnvironment
open FormalRV.System.SysProg Materialize SystemInstrumentPaths SystemInstrumentTrace
open GuardedCallInterface
set_option autoImplicit false

variable {timing : SysParams} {fromEnv toEnv : String → Nat} {ops : List SysOp}
  {memory : Lifetimes.Ledger} {protocol : Protocol.State} {bound : Nat}
  {trace : List Event} {interface : Interface}
  {factories : List VerifiedResources.FactoryFootprint}

def execution (saved : ExecutionComposition.Certificate timing fromEnv ops memory protocol bound)
    (closed : ops.all (opClosed []) = true) :
    ExecutionComposition.Certificate timing toEnv ops memory protocol bound where
  memoryAfter := saved.memoryAfter
  protocolAfter := saved.protocolAfter
  lifetime := by
    have moved := IdentityTransport.memory_run OperandNormalization.identity timing
      (ClosedOperationEnvironment.images fromEnv toEnv ops closed) memory
    simpa only [OperandNormalization.memory, saved.lifetime, Option.map_some] using moved
  protocol := by
    have moved := IdentityTransport.protocol_run OperandNormalization.identity timing
      (ClosedOperationEnvironment.images fromEnv toEnv ops closed) protocol
    have identityProtocol : IdentityTransport.protocol OperandNormalization.identity = id :=
      funext OperandNormalization.protocol
    simpa only [OperandNormalization.protocol, identityProtocol, Option.map_id, saved.protocol]
      using moved
  peakBound := saved.peakBound

def localBody (saved : LocalImplementation timing fromEnv memory protocol bound trace)
    (closed : saved.ops.all (opClosed []) = true) :
    LocalImplementation timing toEnv memory protocol bound trace where
  ops := saved.ops
  reifies := saved.reifies
  execution := execution saved.execution closed

theorem footprint (op : SysOp) (closed : opClosed [] op = true) :
    LifetimeFrame.touched toEnv op = LifetimeFrame.touched fromEnv op := by
  have same := ClosedOperationEnvironment.image fromEnv toEnv op closed
  simp only [LifetimeFrame.touched, LifetimeFrame.opened, same.allocation, same.work,
    same.used, same.release, OperandNormalization.qubit_fn, List.map_id]

def implementation
    (saved : Implementation timing fromEnv (VerifiedResources.factoryDemand factories)
      interface protocol trace) (closed : saved.body.ops.all (opClosed []) = true) :
    Implementation timing toEnv (VerifiedResources.factoryDemand factories)
      interface protocol trace where
  body := localBody saved.body closed
  services := (IdentityTransport.group OperandNormalization.identity timing factories saved.group
    saved.body.ops (ClosedOperationEnvironment.images fromEnv toEnv saved.body.ops closed)).accepted
  footprint := by
    apply List.all_eq_true.mpr
    intro op member
    rw [footprint op (List.all_eq_true.mp closed op member)]
    exact List.all_eq_true.mp saved.footprint op member
  noBorrowedRelease := by
    apply List.all_eq_true.mpr
    intro op member
    have same := ClosedOperationEnvironment.image fromEnv toEnv op
      (List.all_eq_true.mp closed op member)
    simpa only [same.release, OperandNormalization.qubit_fn, List.map_id] using
      List.all_eq_true.mp saved.noBorrowedRelease op member
  validReturn := saved.validReturn

theorem exact_return
    (saved : Implementation timing fromEnv (VerifiedResources.factoryDemand factories)
      interface protocol trace) (closed : saved.body.ops.all (opClosed []) = true) :
    (implementation (toEnv := toEnv) saved closed).summary = saved.summary ∧
      (implementation (toEnv := toEnv) saved closed).body.ops = saved.body.ops ∧
      (implementation (toEnv := toEnv) saved closed).body.execution.memoryAfter =
        saved.body.execution.memoryAfter ∧
      (implementation (toEnv := toEnv) saved closed).body.execution.protocolAfter =
        saved.body.execution.protocolAfter := ⟨rfl, rfl, rfl, rfl⟩

#verify_clean execution
#verify_clean localBody
#verify_clean footprint
#verify_clean implementation
#verify_clean exact_return
end FormalRV.QParamSpecSys.GuardedClosedEnvironment
