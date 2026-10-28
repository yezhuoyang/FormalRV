import FormalRV.QParamSpecSys.Execution.ProtocolInterleaving
import FormalRV.QParamSpecSys.Certificate.VerifiedResources
import FormalRV.QParamSpecSys.Materialize.Materialize

/-!
# Function-call contracts for physical and protocol execution

This module defines `Certificate`, a reusable function-call contract for canonical physical and protocol
execution. `sequential` composes contracts by passing exact outputs, and `parallel` constructs both
global runs from local proofs and complete footprint separation; `verified` builds a contract from a
checked run. These constructors can be nested freely.
-/
namespace FormalRV.QParamSpecSys.ExecutionComposition
open FormalRV.System.SysProg
set_option autoImplicit false

/-- A callee carries its own execution proof, including classical/route effects and peak history. -/
structure Certificate (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (memoryBefore : Lifetimes.Ledger) (protocolBefore : Protocol.State) (bound : Nat) where
  memoryAfter : Lifetimes.Ledger
  protocolAfter : Protocol.State
  lifetime : Lifetimes.run timing env ops memoryBefore = some memoryAfter
  protocol : Protocol.run timing env ops protocolBefore = some protocolAfter
  peakBound : memoryAfter.peak ≤ bound

/-- Sequential clients use the callee's returned leases and record readiness
without reopening it. -/
def sequential {timing : SysParams} {env : String → Nat} {a b : List SysOp}
    {memory : Lifetimes.Ledger} {protocol : Protocol.State} {bound : Nat}
    (first : Certificate timing env a memory protocol bound)
    (second : Certificate timing env b first.memoryAfter first.protocolAfter bound) :
    Certificate timing env (a ++ b) memory protocol bound where
  memoryAfter := second.memoryAfter
  protocolAfter := second.protocolAfter
  lifetime := by rw [Lifetimes.run_append, first.lifetime]; exact second.lifetime
  protocol := by rw [Protocol.run_append, first.protocol]; exact second.protocol
  peakBound := second.peakBound

/-- Independent calls can overlap only with separate complete quantum and classical footprints.
The budget is a caller reservation, not an assumed physical peak; the resulting peak is derived.
-/
theorem parallel {timing : SysParams} {env : String → Nat}
    {a b out : List SysOp} {leftQ rightQ : List Lifetimes.Key}
    {leftC rightC : List Protocol.RecordKey}
    {leftMemory rightMemory globalMemory : Lifetimes.Ledger}
    {leftProtocol rightProtocol globalProtocol : Protocol.State} {leftBound rightBound bound : Nat}
    (left : Certificate timing env a leftMemory leftProtocol leftBound)
    (right : Certificate timing env b rightMemory rightProtocol rightBound)
    (quantumSeparate : List.Disjoint leftQ rightQ)
    (classicalSeparate : List.Disjoint leftC rightC)
    (weave : LifetimeInterleaving.Weave a b out)
    (leftCover : LifetimeInterleaving.covers env leftQ a)
    (rightCover : LifetimeInterleaving.covers env rightQ b)
    (leftWithin : LifetimeInterleaving.within leftQ leftMemory)
    (rightWithin : LifetimeInterleaving.within rightQ rightMemory)
    (leftSane : leftMemory.live.length ≤ leftMemory.peak)
    (rightSane : rightMemory.live.length ≤ rightMemory.peak)
    (memoryPartition : globalMemory.live.Perm (leftMemory.live ++ rightMemory.live))
    (initialPeak : globalMemory.peak ≤ bound) (budget : leftBound + rightBound ≤ bound)
    (leftPorts : ProtocolInterleaving.Covers env leftQ leftC a)
    (rightPorts : ProtocolInterleaving.Covers env rightQ rightC b)
    (leftState : ProtocolInterleaving.Within leftQ leftC leftProtocol)
    (rightState : ProtocolInterleaving.Within rightQ rightC rightProtocol)
    (records : globalProtocol.records.Perm (leftProtocol.records ++ rightProtocol.records))
    (routes : globalProtocol.routes.Perm (leftProtocol.routes ++ rightProtocol.routes))
    (memoryClock : LifetimeInterleaving.chronological env out globalMemory.lastStart)
    (protocolClock : LifetimeInterleaving.chronological env out globalProtocol.lastStart) :
    ∃ result : Certificate timing env out globalMemory globalProtocol bound,
      result.memoryAfter.live.Perm (left.memoryAfter.live ++ right.memoryAfter.live) ∧
      result.protocolAfter.records.Perm
        (left.protocolAfter.records ++ right.protocolAfter.records) ∧
      result.protocolAfter.routes.Perm
        (left.protocolAfter.routes ++ right.protocolAfter.routes) := by
  obtain ⟨memory, memoryRun, memoryOut, peak⟩ := LifetimeInterleaving.run_weave quantumSeparate
    weave left.lifetime right.lifetime leftCover rightCover leftWithin rightWithin leftSane
    rightSane memoryPartition initialPeak
    ((Nat.add_le_add left.peakBound right.peakBound).trans budget) memoryClock
  obtain ⟨protocol, protocolRun, recordsOut, routesOut⟩ := ProtocolInterleaving.run_weave
    quantumSeparate classicalSeparate weave left.protocol right.protocol leftPorts rightPorts
    leftState rightState records routes protocolClock
  exact ⟨⟨memory, protocol, memoryRun, protocolRun, peak⟩, memoryOut, recordsOut, routesOut⟩

/-- Closing a composed root produces the same certificate used by text admission.
The caller checks static support, factory contracts, and the shared reservation envelope.
Neither a global lifetime run nor a global protocol run is an input to this rule.
-/
def verified {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {dataWidth bound : Nat} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint}
    (composed : Certificate timing env ops
      (Lifetimes.initial (VerifiedResources.dataInputs dataWidth)) (Protocol.initial []) bound)
    (supported : ops.all (VerifiedResources.supported env) = true)
    (factoryContracts : ops.all (VerifiedResources.factoryFits timing env factories) = true)
    (returned : VerifiedResources.closed composed.memoryAfter = true)
    (complete : Protocol.complete composed.protocolAfter = true)
    (capacity : MachineContract.check timing env supply bound ops
      (VerifiedResources.factoryDemand factories) = true) :
    VerifiedResources.Certificate timing env supply factories dataWidth (Materialize.asProgram ops)
    where
  ops := ops
  exactTrace := Materialize.flatten_asProgram ops
  supportedTrace := supported
  factoryContracts := factoryContracts
  ledger := composed.memoryAfter
  lifetime := composed.lifetime
  protocol := by
    simp [Protocol.check, Materialize.flatten_asProgram, composed.protocol, complete]
  returned := returned
  capacity := by
    simp only [MachineContract.check, Bool.and_eq_true, decide_eq_true_eq] at capacity ⊢
    exact ⟨⟨capacity.1.1, composed.peakBound.trans capacity.1.2⟩, capacity.2⟩

#verify_clean sequential
#verify_clean parallel
#verify_clean verified
end FormalRV.QParamSpecSys.ExecutionComposition
