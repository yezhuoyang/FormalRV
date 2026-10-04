import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Declared lower bounds justified by mandatory primitive latency.
This reuses the existing duration-floor theorem and does not inspect the chosen start times.
In particular, ancilla preparation and other operations need no measurement/decoder witness. -/
namespace FormalRV.QParamSpecSys.DeclaredLowerBounds
open FormalRV.System.SysProg AuthoredResourceSpec
set_option autoImplicit false

structure OperationCertificate (fields : List (String × Nat)) (timing : SysParams)
    (env : String → Nat) (raw : List SysOp) (dataWidth : Nat) where
  lower : Budget
  declared : readLower fields = some lower
  initialQubits : lower.qubits ≤ dataWidth
  latency : lower.runtimeNs ≤ TextResourceAudit.durationFloor timing env raw

/-- Every independently admitted reordering and retiming must still execute the same payloads. -/
theorem OperationCertificate.every_schedule {fields : List (String × Nat)}
    {timing : SysParams} {env : String → Nat} {raw : List SysOp} {dataWidth : Nat}
    (evidence : OperationCertificate fields timing env raw dataWidth)
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {body : SysProg}
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    evidence.lower.qubits ≤ candidate.ledger.peak ∧
      evidence.lower.runtimeNs ≤ TextResourceAudit.completionNs timing env candidate.ops :=
  ⟨evidence.initialQubits.trans (ProgramResourceBounds.data_qubit_floor candidate),
    evidence.latency.trans (TextResourceAudit.retiming_duration_floor same)⟩

syntax "sys_certify_operation_lower_bounds" : command
syntax "sys_certify_operation_bounded_resources " "from " str : command

open Lean Elab Command in
elab_rules : command
  | `(sys_certify_operation_lower_bounds) => do
    let run (command : Syntax) : CommandElabM Unit := do
      elabCommand command
      if (← get).messages.hasErrors then throwError "operation lower-bound certification stopped"
    let fields := mkIdent `specFields
    let timing := mkIdent `timing
    let program := mkIdent `program
    let raw := mkIdent `raw
    let totals := mkIdent `totals
    let lower := mkIdent `lower_budget
    let certificate := mkIdent `lower_certificate
    run (← `(def $lower := (readLower $fields).get (by decide +kernel)))
    run (← `(def $certificate : OperationCertificate $fields $timing ($program).env $raw
        (($totals).data.eval ($program).env) where
      lower := $lower
      declared := by decide +kernel
      initialQubits := by decide +kernel
      latency := by decide +kernel))
    run (← `(#verify_clean $certificate))
  | `(sys_certify_operation_bounded_resources from $path:str) => do
    elabCommand (← `(sys_certify_scheduled_resources from $path))
    if (← get).messages.hasErrors then throwError "upper-bound admission failed"
    elabCommand (← `(sys_certify_operation_lower_bounds))

#verify_clean OperationCertificate.every_schedule
end FormalRV.QParamSpecSys.DeclaredLowerBounds
