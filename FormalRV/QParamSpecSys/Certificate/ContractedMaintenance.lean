import FormalRV.Compile.Extraction.ContractedExtraction
import FormalRV.QParamSpecSys.Certificate.StructuredResources

/-!
Resource admission for mixed concrete instructions and contracted extraction from Rules2.
This checks the complete materialized system file with the existing resource semantics. It is
not a general QPPM lowering-coverage theorem or a proof that the selected protocol tolerates faults.
The exact signed code and implementation contract are supplied independently. Every opaque job
must name its complete block, workspace and records, and a matching later decoder.
-/
namespace FormalRV.QParamSpecSys.ContractedMaintenance
open FormalRV.System.SysProg FormalRV.QEC.Parametric
open FormalRV.Compile.ContractedExtraction (Contract demand)
set_option autoImplicit false

def validContract (profile : Contract) : Bool :=
  profile.name != "" && 0 < profile.minimumRounds && 0 < profile.ancillasPerRound &&
  0 < profile.minimumRoundNs && 0 < profile.code.stabs.length &&
  profile.code.stabs.length ≤ profile.recordsPerRound &&
  FormalRV.Compile.CodeInterpretation.checkCode profile.code

def extractionFits (profile : Contract) (timing : SysParams) (env : String → Nat)
    (ops : List SysOp) (op : SysOp) : Bool :=
  match op.kind, op.qubits, op.writes with
  | .idleExtract patches rounds, [block, workspace], records =>
    let r := rounds.eval env
    decide (patches.eval env = 1 ∧ profile.minimumRounds ≤ r ∧
      r * profile.minimumRoundNs ≤ opHoldNsAt timing env op.kind) &&
    (block.reg == .data || block.reg == .anc) && workspace.reg == .anc &&
    block.pauli.isNone && workspace.pauli.isNone &&
    decide (Lifetimes.siteKeys env 1 block = (List.range profile.code.n).map
      (fun i ↦ (block.reg, block.idx.eval env + i))) &&
    decide (Lifetimes.siteKeys env 1 workspace =
      (List.range (r * profile.ancillasPerRound)).map
        (fun i ↦ (Reg.anc, workspace.idx.eval env + i))) &&
    records.all (fun band ↦ band.reg == .syndrome) &&
    (match records with
      | [band] => decide (band.lenOf env = r * profile.recordsPerRound)
      | [ordinary, flags] => decide (
          ordinary.lenOf env = r * profile.code.stabs.length ∧
          flags.lenOf env = r * (profile.recordsPerRound - profile.code.stabs.length) ∧
          0 < flags.lenOf env)
      | _ => false) &&
    !op.adaptive && op.work.isEmpty && op.reads.isEmpty && op.consumes.isEmpty &&
    ops.any (fun decoder ↦ match decoder.kind with
      | .decodeSyndrome dr | .decodeSyndromeInput dr _ => decide (dr.eval env = r ∧
          (Protocol.recordKeys env op.writes).all
            (fun key ↦ key ∈ Protocol.recordKeys env decoder.reads) = true ∧
          op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ decoder.startAt.toNs env)
      | _ => false)
  | _, _, _ => false

def supported (profile : Contract) (timing : SysParams) (env : String → Nat)
    (ops : List SysOp) (op : SysOp) : Bool :=
  match op.kind with
  | .idleExtract _ _ => extractionFits profile timing env ops op
  | _ => VerifiedResources.supported env op

def extra (profile : Contract) (factories : List VerifiedResources.FactoryFootprint)
    (axis : MachineContract.Axis) (op : SysOp) : Nat :=
  demand profile axis op + VerifiedResources.factoryDemand factories axis op

/-- Complete system artifact admission. Source lowering coverage is a separate obligation. -/
structure Certificate (profile : Contract) (timing : SysParams) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint)
    (file : FormalRV.QParamSys.Parser.SysFile) where
  contractValid : validContract profile = true
  totals : Totals
  declared : file.totals = some totals
  parameters : StructuredResources.witnessDeclared file = true
  widths : StructuredResources.totalsClosed file totals = true
  timingDeclared : VerifiedResources.timingMatchesHeader timing file.header = true
  fuel : Nat
  ops : List SysOp
  materialized : Materialize.materialize fuel file.witness file.gadgets file.body = some ops
  bounds : ops.all (VerifiedResources.withinDeclarations file.env totals) = true
  supportedTrace : ops.all (supported profile timing file.env ops) = true
  factoriesBound : ops.all (VerifiedResources.factoryFits timing file.env factories) = true
  ledger : Lifetimes.Ledger
  lifetime : Lifetimes.run timing file.env ops
    (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval file.env))) = some ledger
  protocol : (Protocol.check timing file.env [] (Materialize.asProgram ops)).isSome = true
  returned : VerifiedResources.closed ledger = true
  capacity : MachineContract.check timing file.env supply ledger.peak ops
    (extra profile factories) = true

def certify (fuel : Nat) (profile : Contract) (timing : SysParams)
    (supply : MachineContract.Supply) (factories : List VerifiedResources.FactoryFootprint)
    (file : FormalRV.QParamSys.Parser.SysFile) :
    Option (Certificate profile timing supply factories file) := do
  if contractValid : validContract profile = true then
    let totals ← file.totals
    if declared : file.totals = some totals then
      if parameters : StructuredResources.witnessDeclared file = true then
        if widths : StructuredResources.totalsClosed file totals = true then
          if timingDeclared : VerifiedResources.timingMatchesHeader timing file.header = true then
            let ops ← Materialize.materialize fuel file.witness file.gadgets file.body
            if materialized : Materialize.materialize fuel file.witness file.gadgets file.body =
                some ops then
              if bounds : ops.all (VerifiedResources.withinDeclarations file.env totals) = true then
                if supportedTrace : ops.all (supported profile timing file.env ops) = true then
                  if factoriesBound : ops.all
                      (VerifiedResources.factoryFits timing file.env factories) = true then
                    let ledger ← Lifetimes.run timing file.env ops
                      (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval file.env)))
                    if lifetime : Lifetimes.run timing file.env ops (Lifetimes.initial
                        (VerifiedResources.dataInputs (totals.data.eval file.env))) =
                        some ledger then
                      if protocol : (Protocol.check timing file.env []
                          (Materialize.asProgram ops)).isSome = true then
                        if returned : VerifiedResources.closed ledger = true then
                          if capacity : MachineContract.check timing file.env supply ledger.peak
                              ops (extra profile factories) = true then
                            some ⟨contractValid, totals, declared, parameters, widths,
                              timingDeclared, fuel, ops, materialized, bounds, supportedTrace,
                              factoriesBound, ledger, lifetime, protocol, returned, capacity⟩
                          else none
                        else none
                      else none
                    else none
                  else none
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

theorem services_fit {profile : Contract} {timing : SysParams} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {file : FormalRV.QParamSys.Parser.SysFile}
    (certificate : Certificate profile timing supply factories file)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing file.env axis (extra := extra profile factories))
      (MachineContract.traceWindows timing file.env certificate.ops) time ≤
        MachineContract.capacity supply axis :=
  MachineContract.check_service_bound _ _ _ _ _ certificate.capacity axis time

theorem prefix_qubits_fit {profile : Contract} {timing : SysParams}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {file : FormalRV.QParamSys.Parser.SysFile}
    (certificate : Certificate profile timing supply factories file)
    (headOps tailOps : List SysOp) (split : certificate.ops = headOps ++ tailOps)
    (mid : Lifetimes.Ledger)
    (prefixRun : Lifetimes.run timing file.env headOps (Lifetimes.initial
      (VerifiedResources.dataInputs (certificate.totals.data.eval file.env))) = some mid) :
    mid.live.length ≤ supply.qubits := by
  have initialBound : (Lifetimes.initial
      (VerifiedResources.dataInputs (certificate.totals.data.eval file.env))).live.length ≤
      (Lifetimes.initial
        (VerifiedResources.dataInputs (certificate.totals.data.eval file.env))).peak :=
    by simp [Lifetimes.initial]
  have whole := certificate.lifetime
  rw [split] at whole
  exact (Lifetimes.prefix_live_le_final_peak initialBound prefixRun whole).trans
    (MachineContract.check_qubit_bound _ _ _ _ _ certificate.capacity)

theorem every_extraction_paid {profile : Contract} {timing : SysParams}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {file : FormalRV.QParamSys.Parser.SysFile}
    (certificate : Certificate profile timing supply factories file)
    (op : SysOp) (member : op ∈ certificate.ops) (p r : IdxExpr)
    (kind : op.kind = .idleExtract p r) :
    extractionFits profile timing file.env certificate.ops op = true := by
  have accepted := List.all_eq_true.mp certificate.supportedTrace op member
  simpa only [supported, kind] using accepted

#verify_clean services_fit
#verify_clean prefix_qubits_fit
#verify_clean every_extraction_paid
end FormalRV.QParamSpecSys.ContractedMaintenance
