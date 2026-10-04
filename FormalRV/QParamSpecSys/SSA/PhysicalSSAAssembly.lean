import FormalRV.QParamSpecSys.SSA.CompositionalSSA

/-! Reuse protocol write uniqueness and independently proved allocation uniqueness to
construct the existing complete SSA check. Quantum and classical identities remain separate
namespaces; no sorting or duplicate-elimination computation is a proof premise. -/
namespace FormalRV.QParamSpecSys.PhysicalSSAAssembly
open FormalRV.System.SysProg WholeTraceSSA
set_option autoImplicit false

theorem quantum_injective : Function.Injective quantum := WholeTraceSSA.quantum_injective

theorem classical_injective : Function.Injective classical := WholeTraceSSA.classical_injective

theorem separated (qubit : Lifetimes.Key) (record : Protocol.RecordKey) :
    quantum qubit ≠ classical record := WholeTraceSSA.namespaces_disjoint qubit record

theorem checked (env : String → Nat) (ops : List SysOp)
    (allocated : (allocations env ops).Nodup) (written : (ProtocolSSA.writes env ops).Nodup) :
    WholeTraceSSA.check env ops = true := WholeTraceSSA.of_histories allocated written

#verify_clean quantum_injective
#verify_clean classical_injective
#verify_clean separated
#verify_clean checked
end FormalRV.QParamSpecSys.PhysicalSSAAssembly
