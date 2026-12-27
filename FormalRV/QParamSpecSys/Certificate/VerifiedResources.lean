import FormalRV.QParamSpecSys.Execution.Lifetimes
import FormalRV.QParamSpecSys.Execution.Protocol
import FormalRV.QParamSpecSys.Machine.MachineContract

/-!
# Strict resource certificates for physical system regions

This module is the strict resource-certificate entry point for finite physical system regions. All
checks consume the same AST, parameter environment and timing table. Initial ownership consists only of
the declared physical data register (`dataInputs`); ancillas and factory workspace must be requested
(`FactoryServices`, `FactoryFootprint`, `factoryFits`, `factoryFits_contract`). `certify` produces the
`Certificate`, and the `FileCertificate` gives `prefix_qubits_fit`, `services_fit`,
`implementation_services_fit` and `final_identities_unique`. This is a resource and protocol
certificate, not a quantum-circuit or fault-tolerance theorem.
-/

namespace FormalRV.QParamSpecSys.VerifiedResources

open FormalRV.System.SysProg FormalRV.QEC.Parametric

def dataInputs (dataWidth : Nat) : List Lifetimes.Key :=
  (List.range dataWidth).map fun i => (.data, i)

theorem dataInputs_unique (dataWidth : Nat) : Lifetimes.unique (dataInputs dataWidth) = true := by
  have h : (dataInputs dataWidth).Nodup :=
    List.Nodup.map (fun _ _ equality => (Prod.mk.inj equality).2) (List.nodup_range)
  simpa [Lifetimes.unique] using! h

/-- Opaque aggregates and legacy destruction fields need additional implementation contracts. -/
def supported (env : String → Nat) (op : SysOp) : Bool :=
  let physical := (op.qubits ++ op.work).all fun site =>
    site.reg == .data || site.reg == .anc
  let arity := (Lifetimes.keysOf env 1 op.qubits).length
  let kind := match op.kind with
    | .gate1q gate => gate ≤ 4 && arity == 1
    | .gate2q gate => gate ≤ 2 && arity == 2
    | .measure basis => basis ≤ 1 && arity == 1
    | .requestAncilla _ | .releaseAncilla _ => op.qubits.all (fun site => site.reg == .anc)
    | .requestMagic state => state ≤ 1 && arity > 0 &&
        op.work.all (fun site => site.reg == .anc)
    | .route => arity > 0
    | .decodeSyndrome _ | .pauliFrameUpdate => true
    | .decodeSyndromeInput _ input => decide (0 < input.eval env)
    | .idleExtract _ _ | .ppmRotate _ _ _ _ | .ppmRotateNeg _ _ _ _ => false
  physical && kind && op.consumes.isEmpty

/-- No temporary ancilla or factory workspace is silently live at the end of a complete region. -/
def closed (ledger : Lifetimes.Ledger) : Bool :=
  ledger.live.all fun lease => lease.key.1 == .data

/-- Internal service reservations held throughout one factory request, excluding printed traffic.
Every field is mandatory. Zero is an explicit implementation assumption, never an omitted cost.
These are conservative instantaneous bounds, not average work divided by batch duration. -/
structure FactoryServices where
  gates : Nat
  decoders : Nat
  classicalBitsPerUs : Nat
  routedQubitsPerUs : Nat
  deriving DecidableEq, Repr

/-- A request already reserves one virtual factory slot in the primitive service model. -/
def FactoryServices.demand (services : FactoryServices) : MachineContract.Axis → Nat
  | .gates => services.gates
  | .factories => 0
  | .decoders => services.decoders
  | .classical => services.classicalBitsPerUs
  | .routing => services.routedQubitsPerUs
  | .ancilla => 0

/-- Authored per-species factory contract for one request and its entire output port.
The implementation must fit its footprint, latency and internal service reservations. These
inputs are assumptions unless separately discharged by an implementation proof. A request is
one non-pipelined production job; batch yield and output fidelity need additional contracts. -/
structure FactoryFootprint where
  state : Nat
  outputQubits : Nat
  workspaceQubits : Nat
  minimumLatencyNs : Nat
  services : FactoryServices
  deriving DecidableEq, Repr

/-- Missing and ambiguous species contracts are both refused by admission. -/
def factoryFor (factories : List FactoryFootprint) (state : Nat) : Option FactoryFootprint :=
  match factories.filter (fun factory => factory.state == state) with
  | [factory] => some factory
  | _ => none

/-- Extra internal demand shares the ordinary instruction windows and machine capacity proof.
Unresolved lookups evaluate to zero here, but `factoryFits` refuses every such request before
certification. Printed reads/writes and routes are already charged by the primitive weight. -/
def factoryDemand (factories : List FactoryFootprint) (axis : MachineContract.Axis)
    (op : SysOp) : Nat :=
  match op.kind with
  | .requestMagic state =>
    match factoryFor factories state with
    | some factory => factory.services.demand axis
    | none => 0
  | _ => 0

/-- The emitted request must pay the separately supplied factory contract. -/
def factoryFits (timing : SysParams) (env : String → Nat)
    (factories : List FactoryFootprint) (op : SysOp) : Bool :=
  match op.kind with
  | .requestMagic state => match factoryFor factories state with
    | some factory => 0 < factory.outputQubits && 0 < factory.workspaceQubits &&
        0 < factory.minimumLatencyNs &&
        factory.minimumLatencyNs ≤ opHoldNsAt timing env op.kind &&
        (Lifetimes.keysOf env 1 op.qubits).length == factory.outputQubits &&
        factory.workspaceQubits ≤ (Lifetimes.workspaceKeys env op).length
    | none => false
  | _ => true

/-- Admission cannot obtain free factory activity by omitting or duplicating a species contract. -/
theorem factoryFits_contract {timing : SysParams} {env : String → Nat}
    {factories : List FactoryFootprint} {op : SysOp} {state : Nat}
    (kind : op.kind = .requestMagic state)
    (accepted : factoryFits timing env factories op = true) :
    ∃ factory, factoryFor factories state = some factory ∧
      0 < factory.outputQubits ∧ 0 < factory.workspaceQubits ∧
      0 < factory.minimumLatencyNs ∧
      factory.minimumLatencyNs ≤ opHoldNsAt timing env op.kind ∧
      (Lifetimes.keysOf env 1 op.qubits).length = factory.outputQubits ∧
      factory.workspaceQubits ≤ (Lifetimes.workspaceKeys env op).length := by
  simp only [factoryFits, kind] at accepted
  cases lookup : factoryFor factories state with
  | none => simp [lookup] at accepted
  | some factory =>
      simp only [lookup, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at accepted
      exact ⟨factory, rfl, accepted.1.1.1.1.1, accepted.1.1.1.1.2,
        accepted.1.1.1.2, by simpa only [kind] using! accepted.1.1.2,
        accepted.1.2, accepted.2⟩

/-- Proof data binds the lifetime peak and service windows to the very same instruction list. -/
structure Certificate (timing : SysParams) (env : String → Nat) (supply : MachineContract.Supply)
    (factories : List FactoryFootprint) (dataWidth : Nat) (program : SysProg) where
  ops : List SysOp
  exactTrace : Lifetimes.flatten program = some ops
  supportedTrace : ops.all (supported env) = true
  factoryContracts : ops.all (factoryFits timing env factories) = true
  ledger : Lifetimes.Ledger
  lifetime : Lifetimes.run timing env ops (Lifetimes.initial (dataInputs dataWidth)) = some ledger
  protocol : (Protocol.check timing env [] program).isSome = true
  returned : closed ledger = true
  capacity : MachineContract.check timing env supply ledger.peak ops
    (factoryDemand factories) = true

/-- Every emitted magic request uses a resolved contract and the declared latency and footprint. -/
theorem request_contract {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : Certificate timing env supply factories dataWidth program)
    (op : SysOp) (member : op ∈ certificate.ops) (state : Nat)
    (kind : op.kind = .requestMagic state) :
    ∃ factory, factoryFor factories state = some factory ∧
      0 < factory.minimumLatencyNs ∧
      factory.minimumLatencyNs ≤ opHoldNsAt timing env op.kind ∧
      (Lifetimes.keysOf env 1 op.qubits).length = factory.outputQubits ∧
      factory.workspaceQubits ≤ (Lifetimes.workspaceKeys env op).length ∧
      ∀ axis, factoryDemand factories axis op = factory.services.demand axis := by
  obtain ⟨factory, lookup, _, _, positive, latency, output, workspace⟩ :=
    factoryFits_contract kind (List.all_eq_true.mp certificate.factoryContracts op member)
  refine ⟨factory, lookup, positive, latency, output, workspace, ?_⟩
  intro axis
  simp only [factoryDemand, kind, lookup]

/-- Execute the checks and return their proofs; unsupported or invalid programs return `none`. -/
def certify (timing : SysParams) (env : String → Nat) (supply : MachineContract.Supply)
    (factories : List FactoryFootprint) (dataWidth : Nat) (program : SysProg) :
    Option (Certificate timing env supply factories dataWidth program) :=
  match exactTrace : Lifetimes.flatten program with
  | none => none
  | some ops =>
    if supportedTrace : ops.all (supported env) = true then
      if factoryContracts : ops.all (factoryFits timing env factories) = true then
        match lifetime : Lifetimes.run timing env ops
            (Lifetimes.initial (dataInputs dataWidth)) with
        | none => none
        | some ledger =>
          if protocol : (Protocol.check timing env [] program).isSome = true then
            if returned : closed ledger = true then
              if capacity : MachineContract.check timing env supply ledger.peak ops
                  (factoryDemand factories) = true then
                some {
                  ops := ops
                  exactTrace := exactTrace
                  supportedTrace := supportedTrace
                  factoryContracts := factoryContracts
                  ledger := ledger
                  lifetime := lifetime
                  protocol := protocol
                  returned := returned
                  capacity := capacity }
              else none
            else none
          else none
      else none
    else none

/-- Bounds refer to the declared virtual registers, independently of physical pool reuse. -/
def withinDeclarations (env : String → Nat) (totals : Totals) (op : SysOp) : Bool :=
  let qubits := Lifetimes.allocationKeys env op ++ Lifetimes.workspaceKeys env op ++
    Lifetimes.usedKeys env op ++ Lifetimes.releasedKeys env op
  let records := Protocol.recordKeys env (op.reads ++ op.writes)
  qubits.all (fun key => match key.1 with
    | .data => key.2 < totals.data.eval env
    | .anc => key.2 < totals.ancilla.eval env
    | _ => false) &&
  records.all (fun key => key.2 <
    (match key.1 with | .c => totals.c.eval env | .syndrome => totals.syndrome.eval env))

/-- A certificate's timing table must agree with every required emitted hold declaration. -/
def timingMatchesHeader (timing : SysParams)
    (header : FormalRV.QParamSys.Parser.SysHeader) : Bool :=
  [("gate1q", timing.gate1qNs), ("gate2q", timing.gate2qNs),
    ("measure", timing.measureNs), ("request_ancilla", timing.resetNs),
    ("transit", timing.routeLatencyNs), ("decode_syndrome", timing.decoderLatencyNs),
    ("request_magic", timing.magicLatencyNs), ("pauli_frame_update", timing.frameUpdateNs)].all
      (fun expected => header.holds.filter (fun field => field.1 == expected.1) == [expected])

/-- The file's declared witness fixes every parameter; unresolved names and arrays are refused. -/
def parametersDeclared (env : String → Nat) (file : FormalRV.QParamSys.Parser.SysFile)
    (totals : Totals) : Bool :=
  let substitutions := file.witness.map fun binding => (binding.1, IdxExpr.lit binding.2)
  decide file.params.Nodup && decide (file.witness.map Prod.fst).Nodup &&
    file.params.all (fun name => declared file.witness name == some (env name)) &&
    file.witness.all (fun binding => file.params.contains binding.1) &&
    !hasFreeIndex (substProg substitutions (.lit 0) file.body) &&
    [totals.data, totals.ancilla, totals.c, totals.syndrome].all
      (fun expression => !idxHasVar (substIdx substitutions expression))

/-- A complete file also binds input ownership and all register bounds to its parsed header. -/
structure FileCertificate (timing : SysParams) (env : String → Nat)
    (supply : MachineContract.Supply) (factories : List FactoryFootprint)
    (file : FormalRV.QParamSys.Parser.SysFile) where
  totals : Totals
  declared : file.totals = some totals
  timingDeclared : timingMatchesHeader timing file.header = true
  parameterPoint : parametersDeclared env file totals = true
  region : Certificate timing env supply factories (totals.data.eval env) file.body
  bounds : region.ops.all (withinDeclarations env totals) = true

/-- A reusable program proof: every accepted prefix fits the machine's physical qubit pool. -/
theorem prefix_qubits_fit {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : Certificate timing env supply factories dataWidth program)
    (headOps tailOps : List SysOp) (split : certificate.ops = headOps ++ tailOps)
    (mid : Lifetimes.Ledger)
    (prefixRun : Lifetimes.run timing env headOps (Lifetimes.initial (dataInputs dataWidth)) =
      some mid) : mid.live.length ≤ supply.qubits := by
  have initialBound : (Lifetimes.initial (dataInputs dataWidth)).live.length ≤
      (Lifetimes.initial (dataInputs dataWidth)).peak := by simp [Lifetimes.initial]
  have whole := certificate.lifetime
  rw [split] at whole
  exact (Lifetimes.prefix_live_le_final_peak initialBound prefixRun whole).trans
    (MachineContract.check_qubit_bound _ _ _ _ _ certificate.capacity)

/-- Explicit instructions and the factory's internal reservations fit at every instant. -/
theorem services_fit {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : Certificate timing env supply factories dataWidth program)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing env axis (extra := factoryDemand factories))
      (MachineContract.traceWindows timing env certificate.ops) time ≤
        MachineContract.capacity supply axis :=
  MachineContract.check_service_bound _ _ _ _ _ certificate.capacity axis time

/-- An implementation satisfying the declared service reservations fits the same machine.
The hypotheses cover every operation instance and rule out activity outside its window;
they must be proved by an implementation model, not inferred from a resource certificate. -/
theorem implementation_services_fit {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : Certificate timing env supply factories dataWidth program)
    (axis : MachineContract.Axis) (time : Nat) (actual : Window → Nat → Nat)
    (bounded : ∀ window ∈ MachineContract.traceWindows timing env certificate.ops,
      Laws.covers time window = true → actual window time ≤
        MachineContract.weight timing env axis window.2.2 (factoryDemand factories))
    (outside : ∀ window ∈ MachineContract.traceWindows timing env certificate.ops,
      Laws.covers time window = false → actual window time = 0) :
    ((MachineContract.traceWindows timing env certificate.ops).map
      (fun window => actual window time)).sum ≤ MachineContract.capacity supply axis :=
  MachineContract.check_refines_implementation _ _ _ _ _ certificate.capacity
    axis time actual bounded outside

/-- The ledger counts distinct identities, so duplicate names cannot inflate or cancel ownership. -/
theorem final_identities_unique {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : Certificate timing env supply factories dataWidth program) :
    (certificate.ledger.live.map Lifetimes.Lease.key).Nodup :=
  Lifetimes.run_unique
    (Lifetimes.initial_unique _ (dataInputs_unique dataWidth)) certificate.lifetime

#verify_clean dataInputs_unique
#verify_clean factoryFits_contract
#verify_clean request_contract
#verify_clean prefix_qubits_fit
#verify_clean services_fit
#verify_clean implementation_services_fit
#verify_clean final_identities_unique

end FormalRV.QParamSpecSys.VerifiedResources
