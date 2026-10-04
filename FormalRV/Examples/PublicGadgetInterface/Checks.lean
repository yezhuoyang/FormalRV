import FormalRV.QParamSpecSys.Commands.GadgetInterfaceSpec
import FormalRV.QParamSpecSys.Commands.SharedSource
import FormalRV.QParamSpec.Core.ProgramSource

namespace FormalRV.Examples.PublicGadgetInterface
open FormalRV.System.SysProg QParamSpecSys GadgetInterfaceSpec
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

def clause := "resource_interface { borrows: none; private: ancilla[base]; returns: ancilla[base]; private_qubits: 1 total; reads: none; controls: none; writes: none; pending: none; decodes: none; routing: local }"

sys_gadget_interfaces declarations from
  "FormalRV/Examples/PublicGadgetInterface/parallel_returns.sysprog"
sys_def_shared program from "FormalRV/Examples/PublicGadgetInterface/parallel_returns.sysprog"

def declaration : Declaration := (declarations.get ⟨0, by decide⟩).2

def timing : SysParams := ⟨100, 200, 300, 1000, 1000, 2000, 5000, 50⟩
def env : String → Nat := fun _ ↦ 0
def fields : List (String × Nat) :=
  [("prepareReturn_peak_qubits_max", 1), ("prepareReturn_runtime_ns_max", 1000),
   ("prepareReturn_returned_ancilla_qubits", 1)]
def operation : SysOp :=
  { kind := .requestAncilla (.lit 1), qubits := [⟨.anc, .lit 0, none, none⟩],
    startAt := ⟨.lit 0, .ns⟩ }

def sourceOperation : SysOp :=
  { operation with qubits := [⟨.anc, .var "base", none, none⟩] }

theorem implementation_bound :
    (program.gadgets.get ⟨0, by decide⟩).body = .op sourceOperation ∧
    Materialize.instantiateOp [("base", 0)] 0 sourceOperation = operation := by
  constructor <;> rfl

def storage : CallLifetimeContract.Certificate timing env fields "prepareReturn" 0 1000
    [operation] :=
  (CallLifetimeContract.certify timing env fields "prepareReturn" 0 1000 [operation]).get
    (by decide)

def localProof := CallContractAssembly.LocalProof.ofStorage storage

def evidence : MemoryEvidence declaration timing env fields "prepareReturn" 0 1000
    [operation] [CallMemory.Action.primitive operation] where
  localProof := localProof
  publicInterface := ⟨by decide, by decide, by decide, by decide⟩

theorem private_bound :
    declaration.privateQubits.eval env ≤ evidence.localProof.storage.budget.qubits := by
  exact evidence.private_bound

#verify_clean evidence
#verify_clean implementation_bound
#verify_clean private_bound

def main : IO Unit := do
  match parse ["base"] clause with
  | .error error => throw (IO.userError error)
  | .ok parsed =>
    unless reprStr parsed == reprStr declaration do
      throw (IO.userError "parsed declaration differs from the checked memory interface")
  let text ← FormalRV.ProgramSource.readText "FormalRV/Examples/PublicGadgetInterface/parallel_returns.sysprog"
  if (parseNamedResourceSpecs text).isOk then
    throw (IO.userError "legacy reader silently accepted an unchecked public interface")
  for invalid in [clause.replace "1 total" "1 ns", clause.replace "base" "unknown",
      clause.replace "; pending: none" "", clause.replace "pending: none" "surprise: none"] do
    if (parse ["base"] invalid).isOk then
      throw (IO.userError "invalid public interface accepted")
  match GadgetInterfaceSpec.read text with
  | .error error => throw (IO.userError error)
  | .ok interfaces =>
    unless interfaces.map Prod.fst == ["prepareReturn"] do
      throw (IO.userError "public interface did not bind to the gadget")
    IO.println "Public interface: actual SysProg parsed and gadget scope checked"
#eval main
end FormalRV.Examples.PublicGadgetInterface
