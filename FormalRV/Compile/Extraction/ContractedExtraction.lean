import FormalRV.Compile.Extraction.DirectExtraction
import FormalRV.QParamSpecSys.Certificate.VerifiedResources
import FormalRV.QParamSpecSys.Services.GadgetServices

/-!
# Admission of contracted extraction protocols

This module admits the native `Contracted_extraction.compile` opt-in boundary (`Contract`, `certify`,
`Certificate`, `FileCertificate`). The selected protocol is an assumption: it must measure the exact signed
code checks and supply its decoder records, using only the reserved workspace, time and services. This is
not a proof of fault tolerance. The first supported source is one block's extraction followed by decode, and
all fields bind that complete source to the complete emitted trace (`complete_source`, `services_fit`,
`implementation_services_fit`, `prefix_qubits_fit`); no extraction is accepted by the ordinary strict
primitive checker. Symbolic programs are checked at an explicitly supplied environment.
-/

namespace FormalRV.Compile.ContractedExtraction
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open FormalRV.QParamQEC.Syntax (File CodeBlock)
set_option autoImplicit false

/-- Total workspace and records per round, with additional instantaneous internal service costs.
The primitive already charges allocation resets, record traffic and one extraction decoder.
`services` is additional to those charges. It includes any internal resets, routing, factories
and decoding. An implementation must also supply the meaning/order of its extra flag records.
-/
structure Contract where
  name : String
  code : CodeBlock
  minimumRounds : Nat
  ancillasPerRound : Nat
  recordsPerRound : Nat
  minimumRoundNs : Nat
  services : GadgetServices.Profile
  deriving DecidableEq, Repr

def binding (source : File) (contract : Contract) (env : String → Nat)
    (request : DirectExtraction.Request) : Prop :=
  contract.name ≠ "" ∧ 0 < contract.minimumRounds ∧ 0 < contract.ancillasPerRound ∧
  0 < contract.minimumRoundNs ∧ 0 < contract.code.stabs.length ∧
  contract.code.stabs.length ≤ contract.recordsPerRound ∧
  source.codes = [contract.code] ∧ CodeInterpretation.checkCode contract.code = true ∧
  source.gadgets = [] ∧ source.mergedDecls = [] ∧
  source.progFormals = [.fam contract.code.name (.lit 1) "LogicData"] ∧
  source.progQ = some (.lit 1) ∧ source.progC = some (.lit 0) ∧
  request.site.eblk = ⟨"LogicData", .lit 0, .lit 0⟩ ∧ request.site.eblocks = 1 ∧
  request.site.eparents = some [⟨"LogicData", .lit 0, .lit 0, .z, 0⟩] ∧
  contract.minimumRounds ≤ request.rounds.eval env ∧
  request.decodeRounds.eval env = request.rounds.eval env ∧
  request.decodeBand = request.site.edst ∧ request.site.edst.lo.eval env = 0 ∧
  request.site.edst.hi.eval env = request.rounds.eval env * contract.recordsPerRound ∧
  (∃ anc ∈ request.site.eanc, anc.lo.eval env = 0 ∧
    anc.hi.eval env = request.rounds.eval env * contract.ancillasPerRound) ∧
  (∃ width ∈ source.progAnc, width.eval env =
    request.rounds.eval env * contract.ancillasPerRound) ∧
  source.ftotals.tAnc.eval env = request.rounds.eval env * contract.ancillasPerRound ∧
  source.ftotals.tBits.eval env = request.rounds.eval env * contract.recordsPerRound ∧
  source.ftotals.tQubits.eval env = 1

instance (source : File) (contract : Contract) (env : String → Nat)
    (request : DirectExtraction.Request) : Decidable (binding source contract env request) :=
  inferInstanceAs (Decidable (_ ∧ _))

def demand (contract : Contract) (axis : MachineContract.Axis) (op : SysOp) : Nat :=
  match op.kind with
  | .idleExtract _ _ => contract.services.capacity axis
  | _ => 0

private def plain (op : SysOp) : Bool :=
  !op.adaptive && op.work.isEmpty && op.consumes.isEmpty &&
    op.qubits.all (fun site ↦ site.pauli.isNone)

private def records (count : Nat) : List Protocol.RecordKey :=
  (List.range count).map (fun i ↦ (.syndrome, i))

/-- Check the full four-operation interface independently of native expression simplification.
Workspace participates in the extraction's ordinary used-qubit lifetime, not an ignored label.
-/
def traceFits (timing : SysParams) (env : String → Nat) (contract : Contract)
    (rounds : Nat) (ops : List SysOp) : Bool :=
  match ops with
  | [allocate, extract, decode, release] =>
    let width := rounds * contract.ancillasPerRound
    let bits := rounds * contract.recordsPerRound
    let anc := (List.range width).map (fun i ↦ (Reg.anc, i))
    let data := VerifiedResources.dataInputs contract.code.n
    let hold := opHoldNsAt timing env extract.kind
    ops.all plain &&
    (match allocate.kind, extract.kind, decode.kind, release.kind with
    | .requestAncilla n, .idleExtract p r, .decodeSyndrome d, .releaseAncilla m =>
      decide (n.eval env = width ∧ p.eval env = 1 ∧ r.eval env = rounds ∧
        d.eval env = rounds ∧ m.eval env = width)
    | _, _, _, _ => false) &&
    decide (Lifetimes.allocationKeys env allocate = anc ∧
      Lifetimes.usedKeys env extract = data ++ anc ∧
      decode.qubits = [] ∧ Lifetimes.releasedKeys env release = anc) &&
    decide (allocate.startAt.toNs env = 0 ∧ extract.startAt.toNs env = timing.resetNs ∧
      decode.startAt.toNs env = timing.resetNs + hold ∧
      release.startAt.toNs env = timing.resetNs + hold + timing.decoderLatencyNs ∧
      rounds * contract.minimumRoundNs ≤ hold) &&
    allocate.reads.isEmpty && allocate.writes.isEmpty && extract.reads.isEmpty &&
    decode.writes.isEmpty && release.reads.isEmpty && release.writes.isEmpty &&
    decide (Protocol.recordKeys env extract.writes = records bits ∧
      Protocol.recordKeys env decode.reads = records bits)
  | _ => false

/-- These proofs are constructed by checks of the source, artifact and selected assumptions.
The lifetime, record and machine checkers are unchanged; there is no second resource model.
-/
structure Certificate (source : File) (contract : Contract) (timing : SysParams)
    (env : String → Nat) (supply : MachineContract.Supply) (program : SysProg) where
  request : DirectExtraction.Request
  sourceRead : DirectExtraction.read source = some request
  sourceBound : binding source contract env request
  ops : List SysOp
  exactTrace : Lifetimes.flatten program = some ops
  interface : traceFits timing env contract (request.rounds.eval env) ops = true
  ledger : Lifetimes.Ledger
  lifetime : Lifetimes.run timing env ops
    (Lifetimes.initial (VerifiedResources.dataInputs contract.code.n)) = some ledger
  protocol : (Protocol.check timing env [] program).isSome = true
  returned : VerifiedResources.closed ledger = true
  capacity : MachineContract.check timing env supply ledger.peak ops (demand contract) = true

/-- Automatic admission; no supplied intermediate history or resource inequality is needed. -/
def certify (source : File) (contract : Contract) (timing : SysParams)
    (env : String → Nat) (supply : MachineContract.Supply) (program : SysProg) :
    Option (Certificate source contract timing env supply program) := do
  let request ← DirectExtraction.read source
  if sourceRead : DirectExtraction.read source = some request then
    if sourceBound : binding source contract env request then
      let ops ← Lifetimes.flatten program
      if exactTrace : Lifetimes.flatten program = some ops then
        if interface : traceFits timing env contract (request.rounds.eval env) ops = true then
          let ledger ← Lifetimes.run timing env ops
            (Lifetimes.initial (VerifiedResources.dataInputs contract.code.n))
          if lifetime : Lifetimes.run timing env ops
              (Lifetimes.initial (VerifiedResources.dataInputs contract.code.n)) = some ledger then
            if protocol : (Protocol.check timing env [] program).isSome = true then
              if returned : VerifiedResources.closed ledger = true then
                if capacity : MachineContract.check timing env supply ledger.peak ops
                    (demand contract) = true then
                  some ⟨request, sourceRead, sourceBound, ops, exactTrace, interface,
                    ledger, lifetime, protocol, returned, capacity⟩
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

/-- The source and emitted file share their parameter point; declarations bound this same trace.
Machine supply and protocol remain independently supplied assumptions, as with `VerifiedResources`.
-/
structure FileCertificate (source : File) (contract : Contract) (timing : SysParams)
    (supply : MachineContract.Supply) (file : FormalRV.QParamSys.Parser.SysFile) where
  parameters : source.params = file.params ∧ source.witness = file.witness
  totals : Totals
  declared : file.totals = some totals
  dataWidth : totals.data.eval file.env = contract.code.n
  timingDeclared : VerifiedResources.timingMatchesHeader timing file.header = true
  parameterPoint : VerifiedResources.parametersDeclared file.env file totals = true
  region : Certificate source contract timing file.env supply file.body
  bounds : region.ops.all (VerifiedResources.withinDeclarations file.env totals) = true

theorem complete_source {source : File} {contract : Contract} {timing : SysParams}
    {env : String → Nat} {supply : MachineContract.Supply} {program : SysProg}
    (certificate : Certificate source contract timing env supply program) :
    source.body.spine = certificate.request.instructions :=
  DirectExtraction.read_exact certificate.sourceRead

theorem services_fit {source : File} {contract : Contract} {timing : SysParams}
    {env : String → Nat} {supply : MachineContract.Supply} {program : SysProg}
    (certificate : Certificate source contract timing env supply program)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing env axis (extra := demand contract))
      (MachineContract.traceWindows timing env certificate.ops) time ≤
        MachineContract.capacity supply axis :=
  MachineContract.check_service_bound _ _ _ _ _ certificate.capacity axis time

/-- Refinement is conditional on the implementation's full instantaneous demand, including retries.
No activity may escape the reserved window. The bound is not a noisy-channel or decoder theorem.
-/
theorem implementation_services_fit {source : File} {contract : Contract} {timing : SysParams}
    {env : String → Nat} {supply : MachineContract.Supply} {program : SysProg}
    (certificate : Certificate source contract timing env supply program)
    (axis : MachineContract.Axis) (time : Nat) (actual : Window → Nat → Nat)
    (bounded : ∀ window ∈ MachineContract.traceWindows timing env certificate.ops,
      Laws.covers time window = true → actual window time ≤
        MachineContract.weight timing env axis window.2.2 (demand contract))
    (outside : ∀ window ∈ MachineContract.traceWindows timing env certificate.ops,
      Laws.covers time window = false → actual window time = 0) :
    ((MachineContract.traceWindows timing env certificate.ops).map
      (fun window ↦ actual window time)).sum ≤ MachineContract.capacity supply axis :=
  MachineContract.check_refines_implementation _ _ _ _ _ certificate.capacity
    axis time actual bounded outside

theorem prefix_qubits_fit {source : File} {contract : Contract} {timing : SysParams}
    {env : String → Nat} {supply : MachineContract.Supply} {program : SysProg}
    (certificate : Certificate source contract timing env supply program)
    (headOps tailOps : List SysOp) (split : certificate.ops = headOps ++ tailOps)
    (mid : Lifetimes.Ledger)
    (prefixRun : Lifetimes.run timing env headOps
      (Lifetimes.initial (VerifiedResources.dataInputs contract.code.n)) = some mid) :
    mid.live.length ≤ supply.qubits := by
  have initialBound :
      (Lifetimes.initial (VerifiedResources.dataInputs contract.code.n)).live.length ≤
      (Lifetimes.initial (VerifiedResources.dataInputs contract.code.n)).peak :=
    by simp [Lifetimes.initial]
  have whole := certificate.lifetime
  rw [split] at whole
  exact (Lifetimes.prefix_live_le_final_peak initialBound prefixRun whole).trans
    (MachineContract.check_qubit_bound _ _ _ _ _ certificate.capacity)

#verify_clean services_fit
#verify_clean complete_source
#verify_clean implementation_services_fit
#verify_clean prefix_qubits_fit
end FormalRV.Compile.ContractedExtraction
