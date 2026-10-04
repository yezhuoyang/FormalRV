import FormalRV.Examples.CompactGuardedFrames.Specifications
import FormalRV.QParamSpecSys.Guarded.GuardedCallContracts
import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.Execution.ProtocolFrameExecution

/-! The guarded gadget proves its own complete physical, protocol and service contract.
The source is the actual compiler output. Identities and epochs remain arbitrary, and the
whole declared call window is reserved for both choices of the optional ancilla branch.
-/
namespace FormalRV.Examples.CompactGuardedFrames.CellResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open SystemInstrumentPaths SystemInstrumentTrace GadgetServices Materialize
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def timing := Specifications.timing
def env := SourceSSA.scope 0
def band (slot : Nat) : RecordBand := ⟨.lit slot, .lit slot, .c⟩
def site (reg : Reg) (index : Nat) : Site := ⟨reg, .lit index, none, none⟩
def measure (q slot time : Nat) : SysOp :=
  { kind := .measure 1, qubits := [site .data q], writes := [band slot],
    startAt := ⟨.lit time, .ns⟩ }
def decode (slot time : Nat) : SysOp :=
  { kind := .decodeSyndrome (.lit 1), qubits := [], reads := [band slot],
    startAt := ⟨.lit time, .ns⟩ }
def selector (slot time : Nat) : SysOp :=
  { kind := .pauliFrameUpdate, qubits := [], reads := [band slot],
    startAt := ⟨.lit time, .ns⟩ }
def allocate (slot time : Nat) : SysOp :=
  { kind := .requestAncilla (.lit 1), qubits := [site .anc slot],
    startAt := ⟨.lit time, .ns⟩ }
def pulse (slot time : Nat) : SysOp :=
  { kind := .gate1q 0, qubits := [site .anc slot], startAt := ⟨.lit time, .ns⟩ }
def release (slot time : Nat) : SysOp :=
  { kind := .releaseAncilla (.lit 1), qubits := [site .anc slot],
    startAt := ⟨.lit time, .ns⟩ }

def ops (q slot time : Nat) (chosen : Bool) : List SysOp :=
  [measure q slot time, decode slot (time + 300), selector slot (time + 1000)] ++
    if chosen then
      [allocate slot (time + 1500), pulse slot (time + 2500), release slot (time + 3500)]
    else []
def raw (chosen : Bool) : List SysOp :=
  SourceSSA.raw.take 3 ++ if chosen then SourceSSA.raw.drop 3 else []
def events (n q slot time : Nat) (chosen : Bool) : List Event :=
  (raw chosen).map (fun op ↦ ⟨envOf (SourceSSA.localBindings n q slot), time, op⟩)
def noCalls : CallLanguages := fun _ _ _ _ ↦ False
def language (n q slot time : Nat) : Language :=
  paths noCalls (envOf (SourceSSA.localBindings n q slot)) time SourceSSA.cell.body

theorem reifies (n q slot time : Nat) (chosen : Bool) :
    Reifies (events n q slot time chosen) (ops q slot time chosen) := by
  have image := reifies_map (SourceSSA.localBindings n q slot) time (raw chosen)
    (by cases chosen <;> rfl)
  convert image using 1
  cases chosen <;>
    simp [ops, events, raw, SourceSSA.raw_shape, SourceSSA.leaves, SourceSSA.selectorBand,
      SourceSSA.localBindings, measure, decode, selector, allocate, pulse, release, site, band,
      instantiateOp, literalBindings, substOp, substIdx, Time.toNs, nexpr_eval]

theorem paths_exact (n q slot time : Nat) (trace : List Event)
    (permitted : language n q slot time trace) :
    ∃ chosen, trace = events n q slot time chosen := by
  rcases permitted with ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, (rfl | taken), rfl⟩, rfl⟩, rfl⟩
  · exact ⟨false, rfl⟩
  · rcases taken with ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩
    exact ⟨true, rfl⟩

def tick (time : Nat) (chosen : Bool) : Nat := time + if chosen then 3500 else 1000
def memory (q busy peak clock : Nat) : Lifetimes.Ledger := ⟨[⟨(.data, q), busy⟩], peak, clock⟩
def record (slot time : Nat) : Protocol.Record :=
  ⟨(.c, slot), time + 300, some (time + 1000)⟩

theorem local_runs (q slot time busy peak mt pt : Nat) (chosen : Bool)
    (hb : busy ≤ time) (hm : mt ≤ time) (hp : pt ≤ time) :
    Lifetimes.run timing env (ops q slot time chosen) (memory q busy peak mt) =
      some (memory q (time + 300) (if chosen then max peak 2 else max peak 1)
        (tick time chosen)) ∧
    Protocol.run timing env (ops q slot time chosen) ⟨[], [], pt⟩ =
      some ⟨[record slot time], [], tick time chosen⟩ := by
  cases chosen <;>
    simp [ops, measure, decode, selector, allocate, pulse, release, site, band,
      memory, record, tick, Lifetimes.run, Lifetimes.step, Lifetimes.validStep,
      Lifetimes.shapeOK, Lifetimes.unique, Lifetimes.validSites, Lifetimes.keysOf,
      Lifetimes.siteKeys, siteKeysAt, Lifetimes.allocationKeys, Lifetimes.workspaceKeys,
      Lifetimes.releasedKeys, Lifetimes.usedKeys, Lifetimes.available, Lifetimes.advance,
      Protocol.run, Protocol.step, Protocol.validStep, Protocol.routeOK, Protocol.recordsOK,
      Protocol.bandsValid, Protocol.recordKeys, Protocol.bandKeys, Protocol.rawReady,
      Protocol.frameReady, Protocol.advance, RecordBand.lenOf, Time.toNs, nexpr_eval,
      opHoldNsAt, opHoldNs, timing, Specifications.timing, hb, hm, hp]

def profile : Profile := ⟨1, 0, 1, 4, 0, 1⟩
def window (time : Nat) : Reservation := ⟨time, time + 3500, profile⟩

def baseGroup (chosen : Bool) : CertifiedGroup timing env (VerifiedResources.factoryDemand []) :=
  ⟨window 0, ops 0 0 0 chosen, by cases chosen <;> decide +kernel⟩

def relocate (q slot : Nat) : IdentityTransport.Renaming :=
  .ofIndices (fun reg index ↦ index + if reg = .data then q else slot)
    (fun _ index ↦ index + slot)
    (fun _ _ _ equal ↦ Nat.add_right_cancel equal)
    (fun _ _ _ equal ↦ Nat.add_right_cancel equal)

theorem images (q slot : Nat) (chosen : Bool) :
    List.Forall₂ (IdentityTransport.OpImage (relocate q slot) env env)
      (ops 0 0 0 chosen) (ops q slot 0 chosen) := by
  cases chosen <;> repeat' constructor
  all_goals
    simp [ops, measure, decode, selector, allocate, pulse, release, site, band,
      relocate, IdentityTransport.Renaming.ofIndices, Time.toNs, nexpr_eval,
      Materialize.kindExprs, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
      Lifetimes.allocationKeys, Lifetimes.releasedKeys, Lifetimes.workspaceKeys,
      Lifetimes.shapeOK, Lifetimes.validSites, Lifetimes.unique,
      Protocol.recordKeys, Protocol.bandKeys, Protocol.bandsValid, RecordBand.lenOf]

def renamedGroup (q slot : Nat) (chosen : Bool) :
    CertifiedGroup timing env (VerifiedResources.factoryDemand []) :=
  IdentityTransport.group (relocate q slot) timing [] (baseGroup chosen) (ops q slot 0 chosen)
    (images q slot chosen)

theorem shifted_ops (q slot time : Nat) (chosen : Bool) :
    ops q slot time chosen =
      (ops q slot 0 chosen).map (ClockTranslation.operation env time) := by
  cases chosen <;>
    simp [ops, measure, decode, selector, allocate, pulse, release, site, band,
      ClockTranslation.operation, Time.toNs, nexpr_eval, Nat.add_comm]

def service (n q slot time : Nat) (chosen : Bool) :
    GuardedServiceAssembly.Implementation timing env [] (window time)
      (events n q slot time chosen) where
  ops := ops q slot time chosen
  reifies := reifies n q slot time chosen
  services := by
    rw [shifted_ops]
    have shifted := (ClockTranslation.group time (renamedGroup q slot chosen)).accepted
    simpa only [renamedGroup, IdentityTransport.group, baseGroup, ClockTranslation.group,
      ClockTranslation.reservation, window, Nat.zero_add, Nat.add_comm] using shifted
  supported := by cases chosen <;> rfl
  factoryFits := by cases chosen <;> rfl
  timed := by cases chosen <;> rfl

def interface (q slot time : Nat) : GuardedCallInterface.Interface where
  reservation := window time
  ordered := by simp [window]
  borrowed := [(.data, q)]
  privateKeys := [(.anc, slot)]
  privateSlots := 1

def implementation (n q slot time : Nat) (chosen : Bool) :
    GuardedCallInterface.Implementation timing env (VerifiedResources.factoryDemand [])
      (interface q slot time) (Protocol.initial []) (events n q slot time chosen) where
  body := {
    ops := ops q slot time chosen
    reifies := reifies n q slot time chosen
    execution := {
      memoryAfter := memory q (time + 300) (if chosen then 2 else 1) (tick time chosen)
      protocolAfter := ⟨[record slot time], [], tick time chosen⟩
      lifetime := by
        simpa only [Lifetimes.initial, List.map_cons, List.map_nil, List.length_singleton,
          memory, max_eq_right (show 1 ≤ 2 by decide)] using
          (local_runs q slot time 0 1 0 0 chosen (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _)).1
      protocol := (local_runs q slot time 0 1 0 0 chosen (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _)).2
      peakBound := by cases chosen <;> simp [memory, interface] } }
  services := (service n q slot time chosen).services
  footprint := by
    cases chosen <;>
      simp [ops, measure, decode, selector, allocate, pulse, release, site, band,
        interface, GuardedCallInterface.Interface.footprint, LifetimeFrame.touched,
        LifetimeFrame.opened,
        Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
        Lifetimes.releasedKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, nexpr_eval]
  noBorrowedRelease := by
    cases chosen <;>
      simp [ops, measure, decode, selector, allocate, pulse, release, site, band,
        interface, Lifetimes.releasedKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
        nexpr_eval]
  validReturn := by
    simp [GuardedCallInterface.Interface.summary, CallLifetimeContract.retained, memory,
      interface, window, CallMemory.Summary.valid, Lifetimes.unique]

theorem returns_no_private (n q slot time : Nat) (chosen : Bool) :
    (implementation n q slot time chosen).summary = (interface q slot time).summary [] := by
  simp [implementation, GuardedCallInterface.Implementation.summary,
    CallLifetimeContract.retained, memory, interface]

theorem local_contract (n q slot time : Nat) (trace : List Event)
    (permitted : language n q slot time trace) :
    ∃ checked : GuardedCallInterface.Implementation timing env
        (VerifiedResources.factoryDemand []) (interface q slot time) (Protocol.initial []) trace,
      checked.summary = (interface q slot time).summary [] := by
  obtain ⟨chosen, rfl⟩ := paths_exact n q slot time trace permitted
  exact ⟨implementation n q slot time chosen, returns_no_private n q slot time chosen⟩

theorem written_fields (variant : SourceSSA.Variant) (n : Nat) :
    GadgetServiceSpec.readProfile (Specifications.fields variant n) "guardedCell" = some profile ∧
      AuthoredResourceSpec.readBudget (Specifications.fields variant n) "guardedCell_" =
        some ⟨2, 3500⟩ ∧
      CallLifetimeContract.returnCount (Specifications.fields variant n) "guardedCell" =
        some 0 := by
  cases variant <;> exact ⟨rfl, rfl, rfl⟩

theorem local_bounds (n q slot time : Nat) (chosen : Bool) :
    (implementation n q slot time chosen).body.execution.memoryAfter.peak ≤ 2 ∧
      VerifiedResources.closed
        (implementation n q slot time chosen).body.execution.memoryAfter = true ∧
      Protocol.complete (implementation n q slot time chosen).body.execution.protocolAfter = true ∧
      TextResourceAudit.completionNs timing env (ops q slot time chosen) ≤ time + 3500 := by
  refine ⟨(implementation n q slot time chosen).body.execution.peakBound, rfl, rfl, ?_⟩
  exact GuardedServiceAssembly.completion_bound (service n q slot time chosen)

theorem traffic_local (q slot time : Nat) (chosen : Bool) :
    (ops q slot time chosen).all (fun op ↦ (ProtocolFraming.traffic env op).all
      (fun key ↦ decide (key = (.c, slot)))) = true := by
  cases chosen <;>
    simp [ops, measure, decode, selector, allocate, pulse, release, band,
      ProtocolFraming.traffic, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
      nexpr_eval]

theorem protocol_framed (q slot time pt : Nat) (chosen : Bool)
    (records : List Protocol.Record) (clock : pt ≤ time)
    (fresh : ∀ r ∈ records, r.key ≠ (.c, slot)) :
    Protocol.run timing env (ops q slot time chosen) ⟨records, [], pt⟩ =
      some ⟨records ++ [record slot time], [], tick time chosen⟩ := by
  have separate : ∀ op ∈ ops q slot time chosen,
      ProtocolFraming.Separate env ⟨records, [], 0⟩ op := by
    intro op member
    refine ⟨?_, by simp⟩
    intro r found touched
    exact fresh r found (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (traffic_local q slot time chosen) op member)
        r.key touched))
  simpa [ProtocolFraming.framed] using ProtocolFraming.run_framed
    (local_runs q slot time 0 1 0 pt chosen (Nat.zero_le _) (Nat.zero_le _) clock).2 separate

theorem quantum_cover (q slot time : Nat) (chosen : Bool) :
    LifetimeInterleaving.covers env (interface q slot time).footprint
      (ops q slot time chosen) := by
  intro op member key touched
  exact GuardedCallInterface.touched_is_reserved (implementation 0 q slot time chosen)
    op member key touched

theorem protocol_cover (q slot time : Nat) (chosen : Bool) :
    ProtocolInterleaving.Covers env (interface q slot time).footprint [(.c, slot)]
      (ops q slot time chosen) := by
  cases chosen <;>
    simp [ProtocolInterleaving.Covers, ops, measure, decode, selector, allocate, pulse,
      release, site, band, interface, GuardedCallInterface.Interface.footprint,
      ProtocolFraming.traffic, ProtocolFraming.invalidates, Protocol.recordKeys, Protocol.bandKeys,
      RecordBand.lenOf, Lifetimes.allocationKeys, Lifetimes.releasedKeys, Lifetimes.workspaceKeys,
      Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, nexpr_eval]

#verify_clean reifies
#verify_clean paths_exact
#verify_clean local_runs
#verify_clean baseGroup
#verify_clean images
#verify_clean renamedGroup
#verify_clean shifted_ops
#verify_clean service
#verify_clean implementation
#verify_clean returns_no_private
#verify_clean local_contract
#verify_clean written_fields
#verify_clean local_bounds
#verify_clean traffic_local
#verify_clean protocol_framed
#verify_clean quantum_cover
#verify_clean protocol_cover
end FormalRV.Examples.CompactGuardedFrames.CellResources
