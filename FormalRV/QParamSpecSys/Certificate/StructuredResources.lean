import FormalRV.QParamSpecSys.Materialize.Materialize
import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-!
# Resource certificates for bounded loops and calls

This module gives one resource-certificate path for bounded system loops and calls at an explicit file
witness (`witnessDeclared`, `totalsClosed`, `FileCertificate`, `certifyFile`). The source stays
structured, and its declaratively justified verification trace is checked by the same allocation,
protocol and service interpreters as a straight-line file (`region_ops`, `source_expanded`,
`prefix_qubits_fit`, `services_fit`). No call span or representative loop iteration can replace the
operations actually executed.

## Scope

This certifies the explicit-coordinate system semantics. It neither infers an unprinted gadget frame nor
establishes equivalence to a source compiler's hidden calling convention. Runtime guards, recursive calls
and unresolved arrays are unsupported. Full expansion is intended for bounded instances; the
`Composition` modules supply the invariant rules needed for scalable parametric proofs.
-/

namespace FormalRV.QParamSpecSys.StructuredResources

open FormalRV.System.SysProg
open FormalRV.QParamSys.Parser

/-- Every declared parameter has exactly one value; there are no undeclared witness keys. -/
def witnessDeclared (file : SysFile) : Bool :=
  decide file.params.Nodup && decide (file.witness.map Prod.fst).Nodup &&
    file.params.all (Materialize.bound file.witness) &&
    file.witness.all (fun entry => file.params.contains entry.1)

/-- Header widths must be evaluable at that same witness, including every expression subtree. -/
def totalsClosed (file : SysFile) (totals : Totals) : Bool :=
  [totals.data, totals.ancilla, totals.c, totals.syndrome].all
    (Materialize.exprClosed file.witness)

structure FileCertificate (timing : SysParams) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (file : SysFile) where
  totals : Totals
  declared : file.totals = some totals
  parameterPoint : witnessDeclared file = true
  widthsClosed : totalsClosed file totals = true
  timingDeclared : VerifiedResources.timingMatchesHeader timing file.header = true
  fuel : Nat
  ops : List SysOp
  materialized : Materialize.materialize fuel file.witness file.gadgets file.body = some ops
  region : VerifiedResources.Certificate timing file.env supply factories
    (totals.data.eval file.env) (Materialize.asProgram ops)
  bounds : ops.all (VerifiedResources.withinDeclarations file.env totals) = true

/-- The old certificate's trace is exactly the expanded source trace, with no second copy. -/
theorem region_ops {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file) :
    certificate.region.ops = certificate.ops := by
  have exactTrace := certificate.region.exactTrace
  rw [Materialize.flatten_asProgram] at exactTrace
  exact (Option.some.inj exactTrace).symm

/-- Admission supplies a derivation covering the source call bodies and every loop trip. -/
theorem source_expanded {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file) :
    Materialize.Expands file.gadgets file.witness [] [] 0 file.body certificate.ops :=
  (Materialize.materialize_sound certificate.materialized).2

/-- A single rule bounds all instruction prefixes, including prefixes inside a later loop trip. -/
theorem prefix_qubits_fit {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file)
    (headOps tailOps : List SysOp) (split : certificate.ops = headOps ++ tailOps)
    (mid : Lifetimes.Ledger)
    (prefixRun : Lifetimes.run timing file.env headOps
      (Lifetimes.initial (VerifiedResources.dataInputs (certificate.totals.data.eval file.env))) =
        some mid) : mid.live.length ≤ supply.qubits :=
  VerifiedResources.prefix_qubits_fit certificate.region headOps tailOps
    ((region_ops certificate).trans split) mid prefixRun

/-- Service loads are computed over every expanded operation and bounded at every time. -/
theorem services_fit {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : SysFile}
    (certificate : FileCertificate timing supply factories file)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing file.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing file.env certificate.ops) time ≤
        MachineContract.capacity supply axis := by
  rw [← region_ops certificate]
  exact VerifiedResources.services_fit certificate.region axis time

/-- Executable admission returns proof data only after all source and resource checks succeed. -/
def certifyFile (fuel : Nat) (timing : SysParams) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (file : SysFile) :
    Option (FileCertificate timing supply factories file) := do
  match declared : file.totals with
  | none => none
  | some totals =>
    if parameterPoint : witnessDeclared file = true then
      if widthsClosed : totalsClosed file totals = true then
        if timingDeclared : VerifiedResources.timingMatchesHeader timing file.header = true then
          match materialized :
              Materialize.materialize fuel file.witness file.gadgets file.body with
          | none => none
          | some ops => do
            let region ← VerifiedResources.certify timing file.env supply factories
              (totals.data.eval file.env) (Materialize.asProgram ops)
            if bounds : ops.all (VerifiedResources.withinDeclarations file.env totals) = true then
              some {
                totals := totals
                declared := declared
                parameterPoint := parameterPoint
                widthsClosed := widthsClosed
                timingDeclared := timingDeclared
                fuel := fuel
                ops := ops
                materialized := materialized
                region := region
                bounds := bounds }
            else none
        else none
      else none
    else none

#verify_clean region_ops
#verify_clean source_expanded
#verify_clean prefix_qubits_fit
#verify_clean services_fit
#verify_clean certifyFile

end FormalRV.QParamSpecSys.StructuredResources
