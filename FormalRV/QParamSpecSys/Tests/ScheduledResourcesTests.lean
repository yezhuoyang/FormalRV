import FormalRV.QParamSpecSys.Certificate.ScheduledResources
import FormalRV.QParamSpecSys.Tests.ScheduleOrderControls

/-!
Admission controls for an explicit ordering of the original materialized instructions.
The toy files declare all eight nanosecond holds and complete register widths. Positive and
negative results use the unchanged resource/protocol checker behind ScheduledResources.

These controls distinguish chronology, named quantum/record order, and inherited route
invalidation. They do not establish quantum equivalence of a reordered compiler artifact.
-/

namespace FormalRV.QParamSpecSys.ScheduledResourcesTests

open FormalRV.System.SysProg FormalRV.QParamSys.Parser
open ScheduledResources

def timing : SysParams := ScheduleOrderControls.timing
def env : String → Nat := ScheduleOrderControls.env
def supply : MachineContract.Supply := ⟨4, 0, 2, 2, 10000, 10000, 10000⟩

def header : SysHeader where
  cycleNs := some 1
  holds := [("gate1q", 1), ("gate2q", 1), ("measure", 1), ("request_ancilla", 1),
    ("transit", 1), ("decode_syndrome", 1), ("request_magic", 1), ("pauli_frame_update", 1)]

def fileOf (data ancilla classical syndrome : Nat) (ops : List SysOp) : SysFile where
  header := header
  body := Materialize.asProgram ops
  totals := some ⟨.lit data, .lit ancilla, .lit classical, .lit syndrome⟩

def namedOrder (raw : List SysOp) (order : List Nat) : Option Bool :=
  (IndexedSchedule.read env raw order).map (preservesNamedOrder env raw)

def admits (file : SysFile) (order : List Nat) : Bool :=
  (certifyFromHeader 32 supply [] file order).isSome

theorem all_eight_holds_read : HeaderTiming.read header = some timing := by decide +kernel

def scopes : List SysOp := ScheduleOrderControls.scopeA ++ ScheduleOrderControls.scopeB
def scopesFile : SysFile := fileOf 0 2 0 0 scopes

theorem scopes_materialize_exactly :
    Materialize.materialize 32 scopesFile.witness scopesFile.gadgets scopesFile.body =
      some scopes := by decide +kernel

theorem interleaved_scopes_admitted : admits scopesFile [0, 2, 1, 3] = true := by decide +kernel

/-- The peak comes from the original ledger in the admitted ordering. -/
theorem interleaved_scopes_peak_two :
    (certifyFromHeader 32 supply [] scopesFile [0, 2, 1, 3]).map
      (fun result ↦ result.2.region.ledger.peak) = some 2 := by decide +kernel

theorem original_scope_order_refused : admits scopesFile [0, 1, 2, 3] = false := by
  decide +kernel

theorem both_scope_projections_preserved : namedOrder scopes [0, 2, 1, 3] = some true := by
  decide +kernel

/-- This is the same concrete interleaving whose operation multiplicity was already proved. -/
theorem admitted_scopes_are_same_operations :
    (certifyFromHeader 32 supply [] scopesFile [0, 2, 1, 3]).map
      (fun result ↦ result.2.ordered) = some ScheduleOrderControls.interleaved := by
  decide +kernel

theorem scope_multiplicity : scopes.Perm ScheduleOrderControls.interleaved :=
  ScheduleOrderControls.same_operation_occurrences

def hLater : SysOp := {
  kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 1, .ns⟩ }

def zEarlier : SysOp := {
  kind := .gate1q 3, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 0, .ns⟩ }

def quantumRaw : List SysOp := [hLater, zEarlier]
def quantumFile : SysFile := fileOf 1 0 0 0 quantumRaw

/-- Chronological resource feasibility alone would accept reversal of the original H/Z order. -/
theorem reversed_quantum_order_is_resource_feasible :
    (VerifiedResources.certify timing env supply [] 1
      (Materialize.asProgram [zEarlier, hLater])).isSome = true := by decide +kernel

theorem same_qubit_reversal_fails_projection : namedOrder quantumRaw [1, 0] = some false := by
  decide +kernel

theorem same_qubit_reversal_refused : admits quantumFile [1, 0] = false := by decide +kernel

def syndromeZero : RecordBand := ⟨.lit 0, .lit 0, .syndrome⟩

def measured : SysOp := {
  kind := .measure 1, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 0, .ns⟩
  writes := [syndromeZero] }

def decoder : SysOp := {
  kind := .decodeSyndrome (.lit 1), qubits := [], startAt := ⟨.lit 2, .ns⟩
  reads := [syndromeZero] }

def consumer : SysOp := {
  kind := .pauliFrameUpdate, qubits := [Site.dataAt (.lit 1)], startAt := ⟨.lit 1, .ns⟩
  reads := [syndromeZero] }

def recordRaw : List SysOp := [measured, decoder, consumer]
def recordFile : SysFile := fileOf 2 0 0 1 recordRaw

theorem decoder_consumer_dependency_is_read_read :
    decoder.writes = [] ∧ consumer.writes = [] ∧
    Protocol.recordKeys env decoder.reads = [(.syndrome, 0)] ∧
    Protocol.recordKeys env consumer.reads = [(.syndrome, 0)] := by decide +kernel

/-- Quantum-key projections permit this candidate; the shared record projection forbids it. -/
theorem record_reversal_preserves_quantum_projections :
    ((IndexedSchedule.read env recordRaw [0, 2, 1]).map fun schedule ↦
      (recordRaw.flatMap (quantumKeys env)).all fun key ↦
        IndexedSchedule.projectIds (quantumStream env recordRaw key) schedule.order ==
          IndexedSchedule.projectIds (quantumStream env recordRaw key)
            (List.finRange recordRaw.length)) = some true := by decide +kernel

theorem read_read_reversal_fails_projection : namedOrder recordRaw [0, 2, 1] = some false := by
  decide +kernel

theorem read_read_reversal_refused : admits recordFile [0, 2, 1] = false := by decide +kernel

def spanningRoute : SysOp := {
  kind := .route
  qubits := [Site.dataAt (.lit 0), Site.dataAt (.lit 1), Site.dataAt (.lit 2)]
  startAt := ⟨.lit 0, .ns⟩ }

def routedGate : SysOp := {
  kind := .gate2q 0, qubits := [Site.dataAt (.lit 0), Site.dataAt (.lit 1)]
  startAt := ⟨.lit 3, .ns⟩ }

def invalidatingRoute : SysOp := {
  kind := .route, qubits := [Site.dataAt (.lit 2), Site.dataAt (.lit 3)]
  startAt := ⟨.lit 1, .ns⟩ }

def routeRaw : List SysOp := [spanningRoute, routedGate, invalidatingRoute]
def routeOrdered : List SysOp := [spanningRoute, invalidatingRoute, routedGate]
def routeFile : SysFile := fileOf 4 0 0 0 routeRaw

theorem spanning_route_order_preserves_named_projections :
    namedOrder routeRaw [0, 2, 1] = some true := by decide +kernel

/-- No allocation or gate overlap explains the failure; the exact lifetime run succeeds. -/
theorem spanning_route_lifetimes_feasible :
    Lifetimes.run timing env routeOrdered (Lifetimes.initial (VerifiedResources.dataInputs 4)) =
      some ⟨[⟨(.data, 0), 4⟩, ⟨(.data, 1), 4⟩, ⟨(.data, 2), 2⟩, ⟨(.data, 3), 2⟩], 4, 3⟩ := by
  decide +kernel

theorem spanning_route_gate_initially_licensed :
    Protocol.routeOK env (Protocol.advance timing env (Protocol.initial []) spanningRoute)
      routedGate = true := by decide +kernel

/-- Touching the third member of a spanning route destroys its gate capability on the first two. -/
theorem spanning_route_gate_loses_license :
    Protocol.routeOK env
      (Protocol.advance timing env
        (Protocol.advance timing env (Protocol.initial []) spanningRoute) invalidatingRoute)
      routedGate = false := by decide +kernel

theorem spanning_route_protocol_refused :
    Protocol.run timing env routeOrdered (Protocol.initial []) = none := by decide +kernel

theorem spanning_route_strict_region_refused :
    (VerifiedResources.certify timing env supply [] 4
      (Materialize.asProgram routeOrdered)).isSome = false := by decide +kernel

theorem spanning_route_wrapper_refused : admits routeFile [0, 2, 1] = false := by decide +kernel

#verify_clean all_eight_holds_read
#verify_clean scopes_materialize_exactly
#verify_clean interleaved_scopes_admitted
#verify_clean interleaved_scopes_peak_two
#verify_clean original_scope_order_refused
#verify_clean both_scope_projections_preserved
#verify_clean admitted_scopes_are_same_operations
#verify_clean scope_multiplicity
#verify_clean reversed_quantum_order_is_resource_feasible
#verify_clean same_qubit_reversal_fails_projection
#verify_clean same_qubit_reversal_refused
#verify_clean decoder_consumer_dependency_is_read_read
#verify_clean record_reversal_preserves_quantum_projections
#verify_clean read_read_reversal_fails_projection
#verify_clean read_read_reversal_refused
#verify_clean spanning_route_order_preserves_named_projections
#verify_clean spanning_route_lifetimes_feasible
#verify_clean spanning_route_gate_initially_licensed
#verify_clean spanning_route_gate_loses_license
#verify_clean spanning_route_protocol_refused
#verify_clean spanning_route_strict_region_refused
#verify_clean spanning_route_wrapper_refused

end FormalRV.QParamSpecSys.ScheduledResourcesTests
