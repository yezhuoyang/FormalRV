import FormalRV.QParamSpecSys.LowerBounds.ProtocolCausalBounds
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Lower claims read from named resource clauses. Their meaning quantifies over
independently admitted retimings of the source; the selected schedule is not an input
to the causal cost. This module reuses the canonical protocol and resource theorems. -/
namespace FormalRV.QParamSpecSys.DeclaredLowerBounds
open FormalRV.System.SysProg AuthoredResourceSpec SourceScheduleBounds

def readLower (fields : List (String × Nat)) : Option Budget := do
  return ⟨← required fields "peak_qubits_min", ← required fields "runtime_ns_min"⟩

structure MeasurementDecode (timing : SysParams) (env : String → Nat)
    (raw : List SysOp) (lower : Nat) where
  measurement : Fin raw.length
  decoder : Fin raw.length
  ordered : [measurement, decoder].Sublist (List.finRange raw.length)
  basis : Nat
  rounds : FormalRV.QEC.Parametric.IdxExpr
  key : Protocol.RecordKey
  measured : (raw.get measurement).kind = .measure basis
  decoded : (raw.get decoder).kind = .decodeSyndrome rounds
  written : key ∈ Protocol.recordKeys env (raw.get measurement).writes
  reads : key ∈ Protocol.recordKeys env (raw.get decoder).reads
  bound : lower ≤ opHoldNsAt timing env (raw.get measurement).kind +
    opHoldNsAt timing env (raw.get decoder).kind

theorem MeasurementDecode.every_schedule {timing : SysParams} {env : String → Nat}
    {raw : List SysOp} {lower : Nat} (evidence : MeasurementDecode timing env raw lower)
    (schedule : Retiming env raw) {before after : Protocol.State}
    (legal : Protocol.run timing env schedule.ops before = some after) :
    lower ≤ TextResourceAudit.completionNs timing env schedule.ops :=
  evidence.bound.trans (ProtocolCausalBounds.source_lower schedule legal evidence.ordered
    evidence.measured evidence.decoded evidence.written evidence.reads)

structure Certificate (fields : List (String × Nat)) (timing : SysParams)
    (env : String → Nat) (raw : List SysOp) (dataWidth : Nat) where
  lower : Budget
  declared : readLower fields = some lower
  initialQubits : lower.qubits ≤ dataWidth
  causality : MeasurementDecode timing env raw lower.runtimeNs

theorem Certificate.every_schedule {fields : List (String × Nat)} {timing : SysParams}
    {env : String → Nat} {raw : List SysOp} {dataWidth : Nat}
    (evidence : Certificate fields timing env raw dataWidth)
    (schedule : Retiming env raw) {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {body : SysProg}
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth body)
    (same : candidate.ops = schedule.ops) :
    evidence.lower.qubits ≤ candidate.ledger.peak ∧
      evidence.lower.runtimeNs ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  constructor
  · exact evidence.initialQubits.trans (ProgramResourceBounds.data_qubit_floor candidate)
  · rw [same]
    cases runEq : Protocol.run timing env candidate.ops (Protocol.initial []) with
    | none =>
        have accepted := candidate.protocol
        simp [Protocol.check, candidate.exactTrace, runEq] at accepted
    | some next =>
        exact evidence.causality.every_schedule schedule (by simpa only [same] using runEq)

def findIndices (timing : SysParams) (env : String → Nat) (raw : List SysOp)
    (lower : Nat) : List Nat := Id.run do
  for (decoder, b) in raw.zipIdx do
    if let .decodeSyndrome _ := decoder.kind then
      let reads := Protocol.recordKeys env decoder.reads
      for (measurement, a) in raw.zipIdx do
        if let .measure _ := measurement.kind then
          if a < b && lower ≤ opHoldNsAt timing env measurement.kind +
              opHoldNsAt timing env decoder.kind &&
              (Protocol.recordKeys env measurement.writes).any (reads.contains ·) then
            return [a, b]
  return []

structure ServiceCertificate (fields : List (String × Nat)) (timing : SysParams)
    (env : String → Nat) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (raw : List SysOp)
    (dataWidth : Nat) where
  lower : Budget
  declared : readLower fields = some lower
  initialQubits : lower.qubits ≤ dataWidth
  axis : MachineContract.Axis
  work : MachineContract.capacity supply axis * (lower.runtimeNs - 1) <
    ProgramResourceBounds.work timing env factories axis raw

theorem ServiceCertificate.every_schedule {fields : List (String × Nat)} {timing : SysParams}
    {env : String → Nat} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {raw : List SysOp} {dataWidth : Nat}
    (evidence : ServiceCertificate fields timing env supply factories raw dataWidth)
    {body : SysProg}
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    evidence.lower.qubits ≤ candidate.ledger.peak ∧
      evidence.lower.runtimeNs ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  constructor
  · exact evidence.initialQubits.trans (ProgramResourceBounds.data_qubit_floor candidate)
  · have area := ProgramResourceBounds.every_schedule_work_floor raw candidate same evidence.axis
      (TextResourceAudit.completionNs timing env candidate.ops) (by
        intro window member
        obtain ⟨op, present, equal⟩ := List.mem_map.mp member
        subst window
        exact SourceScheduleBounds.completion_member timing env present)
    by_contra failed
    have tooEarly : TextResourceAudit.completionNs timing env candidate.ops ≤
        evidence.lower.runtimeNs - 1 := by omega
    have product := Nat.mul_le_mul_left (MachineContract.capacity supply evidence.axis) tooEarly
    exact (Nat.not_lt_of_ge (area.trans product)) evidence.work

def findService (timing : SysParams) (env : String → Nat) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (raw : List SysOp) (lower : Nat) :
    Option MachineContract.Axis :=
  MachineContract.Axis.all.find? fun axis ↦ decide
    (MachineContract.capacity supply axis * (lower - 1) <
      ProgramResourceBounds.work timing env factories axis raw)

syntax "sys_certify_causal_lower_bounds" : command
syntax "sys_certify_bounded_resources " "from " str : command
syntax "sys_certify_service_lower_bounds" : command
syntax "sys_certify_service_bounded_resources " "from " str : command

open Lean Elab Command in
elab_rules : command
  | `(sys_certify_causal_lower_bounds) => do
    let run (command : Syntax) : CommandElabM Unit := do
      elabCommand command
      if (← get).messages.hasErrors then throwError "causal lower-bound certification stopped"
    let fields := mkIdent `specFields
    let timing := mkIdent `timing
    let program := mkIdent `program
    let raw := mkIdent `raw
    let totals := mkIdent `totals
    let lower := mkIdent `lower_budget
    let ids := mkIdent `lower_indices
    let a := mkIdent `lower_measurement
    let b := mkIdent `lower_decoder
    let key := mkIdent `lower_record
    let certificate := mkIdent `lower_certificate
    run (← `(def $lower := (readLower $fields).get (by decide +kernel)))
    run (← `(sys_order $ids := findIndices $timing ($program).env $raw ($lower).runtimeNs))
    run (← `(def $a : Fin ($raw).length :=
      ⟨($ids)[0]'(by decide +kernel), by decide +kernel⟩))
    run (← `(def $b : Fin ($raw).length :=
      ⟨($ids)[1]'(by decide +kernel), by decide +kernel⟩))
    run (← `(def $key :=
      ((Protocol.recordKeys ($program).env (($raw).get $a).writes).find?
        ((Protocol.recordKeys ($program).env (($raw).get $b).reads).contains ·)).get
          (by decide +kernel)))
    run (← `(def $certificate : Certificate $fields $timing ($program).env $raw
        (($totals).data.eval ($program).env) where
      lower := $lower
      declared := by decide +kernel
      initialQubits := by decide +kernel
      causality := {
        measurement := $a
        decoder := $b
        ordered := by decide +kernel
        basis := match (($raw).get $a).kind with | .measure basis => basis | _ => 0
        rounds := match (($raw).get $b).kind with
          | .decodeSyndrome rounds => rounds | _ => .lit 0
        key := $key
        measured := by decide +kernel
        decoded := by decide +kernel
        written := by decide +kernel
        reads := by decide +kernel
        bound := by decide +kernel }))
    run (← `(#verify_clean $certificate))
  | `(sys_certify_bounded_resources from $path:str) => do
    elabCommand (← `(sys_certify_scheduled_resources from $path))
    if (← get).messages.hasErrors then throwError "upper-bound admission failed"
    elabCommand (← `(sys_certify_causal_lower_bounds))
  | `(sys_certify_service_lower_bounds) => do
    let run (command : Syntax) : CommandElabM Unit := do
      elabCommand command
      if (← get).messages.hasErrors then throwError "service lower-bound certification stopped"
    let fields := mkIdent `specFields
    let timing := mkIdent `timing
    let program := mkIdent `program
    let raw := mkIdent `raw
    let totals := mkIdent `totals
    let supply := mkIdent `supply
    let factories := mkIdent `factories
    let lower := mkIdent `lower_budget
    let axis := mkIdent `lower_service
    let certificate := mkIdent `lower_certificate
    run (← `(def $lower := (readLower $fields).get (by decide +kernel)))
    run (← `(def $axis :=
      (findService $timing ($program).env $supply $factories $raw ($lower).runtimeNs).get
        (by decide +kernel)))
    run (← `(def $certificate : ServiceCertificate $fields $timing ($program).env $supply
        $factories $raw (($totals).data.eval ($program).env) where
      lower := $lower
      declared := by decide +kernel
      initialQubits := by decide +kernel
      axis := $axis
      work := by decide +kernel))
    run (← `(#verify_clean $certificate))
  | `(sys_certify_service_bounded_resources from $path:str) => do
    elabCommand (← `(sys_certify_scheduled_resources from $path))
    if (← get).messages.hasErrors then throwError "upper-bound admission failed"
    elabCommand (← `(sys_certify_service_lower_bounds))

#verify_clean MeasurementDecode.every_schedule
#verify_clean Certificate.every_schedule
#verify_clean ServiceCertificate.every_schedule
end FormalRV.QParamSpecSys.DeclaredLowerBounds
