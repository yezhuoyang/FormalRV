import FormalRV.QParamSpecSys.Materialize.IndexedSchedule
import FormalRV.QParamSpecSys.Execution.LifetimeFrame
import FormalRV.QParamSpecSys.Certificate.HeaderTiming

/-!
# Resource admission for an indexed instruction ordering

This module admits resources for an explicit indexed ordering of the actual materialized instructions.
Every touched quantum key and every read or write record keeps its original instruction-ID projection
(`quantumKeys`, `recordKeys`, `quantumStream`, `recordStream`, `preservesNamedOrder`, `quantum_order`,
`record_order`). The strict checker then checks the entire ordered list, including route state: named
projections alone need not preserve an inherited route spanning several streams. The `FileCertificate`
is produced by `certifyFile` and `certifyFromHeader`, and gives `ordered_bounds`, `prefix_qubits_fit`,
`services_fit` and `raw_services_fit`.

## Scope

This is a resource and named-dependency certificate. It does not prove that reordered primitive
instruments commute or that the complete original source has the same quantum meaning; no quantum
equivalence follows merely from a permutation, chronology or successful resource check. The allocation
ledger, protocol, service windows and factory contracts are reused unchanged.
-/

namespace FormalRV.QParamSpecSys.ScheduledResources

open FormalRV.System.SysProg FormalRV.QParamSys.Parser

def quantumKeys (env : String → Nat) (op : SysOp) : List Lifetimes.Key :=
  LifetimeFrame.touched env op

def recordKeys (env : String → Nat) (op : SysOp) : List Protocol.RecordKey :=
  Protocol.recordKeys env (op.reads ++ op.writes)

def quantumStream (env : String → Nat) (raw : List SysOp) (key : Lifetimes.Key)
    (index : Fin raw.length) : Bool := (quantumKeys env (raw.get index)).contains key

def recordStream (env : String → Nat) (raw : List SysOp) (key : Protocol.RecordKey)
    (index : Fin raw.length) : Bool := (recordKeys env (raw.get index)).contains key

/-- Streams come from every actual named footprint, never from arbitrary caller stream labels. -/
def preservesNamedOrder (env : String → Nat) (raw : List SysOp)
    (schedule : IndexedSchedule.Witness env raw) : Bool :=
  (raw.flatMap (quantumKeys env)).all (fun key ↦
    IndexedSchedule.projectIds (quantumStream env raw key) schedule.order ==
      IndexedSchedule.projectIds (quantumStream env raw key) (List.finRange raw.length)) &&
  (raw.flatMap (recordKeys env)).all (fun key ↦
    IndexedSchedule.projectIds (recordStream env raw key) schedule.order ==
      IndexedSchedule.projectIds (recordStream env raw key) (List.finRange raw.length))

theorem quantum_order {env : String → Nat} {raw : List SysOp}
    {schedule : IndexedSchedule.Witness env raw}
    (accepted : preservesNamedOrder env raw schedule = true) (key : Lifetimes.Key)
    (member : key ∈ raw.flatMap (quantumKeys env)) :
    IndexedSchedule.RespectsStream schedule (quantumStream env raw key) := by
  simp only [preservesNamedOrder, Bool.and_eq_true] at accepted
  exact beq_iff_eq.mp (List.all_eq_true.mp accepted.1 key member)

/-- Decoder and consumer reads share the same record stream, even when neither writes it. -/
theorem record_order {env : String → Nat} {raw : List SysOp}
    {schedule : IndexedSchedule.Witness env raw}
    (accepted : preservesNamedOrder env raw schedule = true) (key : Protocol.RecordKey)
    (member : key ∈ raw.flatMap (recordKeys env)) :
    IndexedSchedule.RespectsStream schedule (recordStream env raw key) := by
  simp only [preservesNamedOrder, Bool.and_eq_true] at accepted
  exact beq_iff_eq.mp (List.all_eq_true.mp accepted.2 key member)

structure FileCertificate (timing : SysParams) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (file : SysFile) where
  totals : Totals
  declared : file.totals = some totals
  parameterPoint : StructuredResources.witnessDeclared file = true
  widthsClosed : StructuredResources.totalsClosed file totals = true
  timingDeclared : VerifiedResources.timingMatchesHeader timing file.header = true
  fuel : Nat
  raw : List SysOp
  materialized : Materialize.materialize fuel file.witness file.gadgets file.body = some raw
  schedule : IndexedSchedule.Witness file.env raw
  orderPreserved : preservesNamedOrder file.env raw schedule = true
  region : VerifiedResources.Certificate timing file.env supply factories
    (totals.data.eval file.env) (Materialize.asProgram (IndexedSchedule.select raw schedule.order))
  bounds : raw.all (VerifiedResources.withinDeclarations file.env totals) = true

def FileCertificate.ordered {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file) : List SysOp :=
  IndexedSchedule.select certificate.raw certificate.schedule.order

theorem region_ops {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file) :
    certificate.region.ops = certificate.ordered := by
  have exactTrace := certificate.region.exactTrace
  rw [Materialize.flatten_asProgram] at exactTrace
  exact (Option.some.inj exactTrace).symm

theorem source_expanded {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file) :
    Materialize.Expands file.gadgets file.witness [] [] 0 file.body certificate.raw :=
  (Materialize.materialize_sound certificate.materialized).2

theorem exact_occurrences {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file) :
    certificate.ordered.Perm certificate.raw := certificate.schedule.ops_perm

theorem ordered_bounds {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file) :
    certificate.ordered.all (VerifiedResources.withinDeclarations file.env certificate.totals) =
      true := by
  apply List.all_eq_true.mpr
  intro op member
  exact List.all_eq_true.mp certificate.bounds op
    ((exact_occurrences certificate).mem_iff.mp member)

/-- Peak is computed once by the original ledger, in the explicitly selected event order. -/
theorem prefix_qubits_fit {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file)
    (headOps tailOps : List SysOp) (split : certificate.ordered = headOps ++ tailOps)
    (mid : Lifetimes.Ledger)
    (prefixRun : Lifetimes.run timing file.env headOps
      (Lifetimes.initial (VerifiedResources.dataInputs (certificate.totals.data.eval file.env))) =
        some mid) : mid.live.length ≤ supply.qubits :=
  VerifiedResources.prefix_qubits_fit certificate.region headOps tailOps
    ((region_ops certificate).trans split) mid prefixRun

theorem services_fit {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing file.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing file.env certificate.ordered) time ≤
        MachineContract.capacity supply axis := by
  rw [← region_ops certificate]
  exact VerifiedResources.services_fit certificate.region axis time

/-- Identical instruction windows preserve service load; peak qubits are checked separately. -/
theorem loadAt_permutation (timing : SysParams) (env : String → Nat) (weight : SysOp → Nat)
    {left right : List SysOp} (permutation : left.Perm right) (time : Nat) :
    Laws.loadAt weight (MachineContract.traceWindows timing env left) time =
      Laws.loadAt weight (MachineContract.traceWindows timing env right) time := by
  unfold Laws.loadAt MachineContract.traceWindows
  exact (((permutation.map _).filter _).map _).sum_eq

/-- Every original operation's service contribution survives the indexed ordering. -/
theorem raw_services_fit {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing file.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing file.env certificate.raw) time ≤
        MachineContract.capacity supply axis := by
  rw [← loadAt_permutation timing file.env _ (exact_occurrences certificate) time]
  exact services_fit certificate axis time

def certifyFile (fuel : Nat) (timing : SysParams) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (file : SysFile) (order : List Nat) :
    Option (FileCertificate timing supply factories file) := do
  match declared : file.totals with
  | none => none
  | some totals =>
    if parameterPoint : StructuredResources.witnessDeclared file = true then
      if widthsClosed : StructuredResources.totalsClosed file totals = true then
        if timingDeclared : VerifiedResources.timingMatchesHeader timing file.header = true then
          match materialized :
              Materialize.materialize fuel file.witness file.gadgets file.body with
          | none => none
          | some raw => do
            let schedule ← IndexedSchedule.read file.env raw order
            if orderPreserved : preservesNamedOrder file.env raw schedule = true then
              let region ← VerifiedResources.certify timing file.env supply factories
                (totals.data.eval file.env)
                (Materialize.asProgram (IndexedSchedule.select raw schedule.order))
              if bounds : raw.all (VerifiedResources.withinDeclarations file.env totals) = true then
                some {
                  totals := totals
                  declared := declared
                  parameterPoint := parameterPoint
                  widthsClosed := widthsClosed
                  timingDeclared := timingDeclared
                  fuel := fuel
                  raw := raw
                  materialized := materialized
                  schedule := schedule
                  orderPreserved := orderPreserved
                  region := region
                  bounds := bounds }
              else none
            else none
        else none
      else none
    else none

/-- Read timing with the existing header reader; capacity and factory assumptions stay explicit. -/
def certifyFromHeader (fuel : Nat) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (file : SysFile) (order : List Nat) :
    Option ((timing : SysParams) × FileCertificate timing supply factories file) := do
  let timing ← HeaderTiming.read file.header
  let certificate ← certifyFile fuel timing supply factories file order
  return ⟨timing, certificate⟩

#verify_clean quantum_order
#verify_clean record_order
#verify_clean region_ops
#verify_clean source_expanded
#verify_clean exact_occurrences
#verify_clean ordered_bounds
#verify_clean prefix_qubits_fit
#verify_clean services_fit
#verify_clean loadAt_permutation
#verify_clean raw_services_fit
#verify_clean certifyFile
#verify_clean certifyFromHeader

end FormalRV.QParamSpecSys.ScheduledResources
