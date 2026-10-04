import FormalRV.Examples.GuardedInstrument.SymbolicStateLoop
import FormalRV.QParamSpecSys.Guarded.GuardedServiceAssembly
import FormalRV.QParamSpecSys.Guarded.GuardedServiceContracts
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.Services.BandwidthVolume

/-! Service and runtime bounds for every count and every branch of the parsed guarded loop.
One local service proof is translated and composed; no whole-loop branch enumeration is used. -/
namespace FormalRV.Examples.GuardedInstrument.SymbolicStateLoop
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentPaths SystemInstrumentTrace GadgetServices GuardedServiceAssembly
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def loopProfile : Profile := ⟨1, 0, 0, 4, 0, 0⟩
def loopWindow (start count : Nat) : Reservation :=
  ⟨2000 + start * 700, 2000 + (start + count) * 700, loopProfile⟩

def localOps (chosen : Bool) : List SysOp :=
  [operation false 0] ++ if chosen then [operation true 250] else []

def iterationGroup (chosen : Bool) :
    CertifiedGroup timing env (VerifiedResources.factoryDemand []) where
  reservation := ⟨0, 700, loopProfile⟩
  ops := localOps chosen
  accepted := by cases chosen <;> decide +kernel

def sourceOps (chosen : Bool) : List SysOp :=
  [operation false 2000] ++ if chosen then [operation true 2250] else []

def iterationEvents (n i : Nat) (chosen : Bool) : List Event :=
  (sourceOps chosen).map (fun op ↦ ⟨Materialize.envOf [("i", i), ("n", n)], i * 700, op⟩)

theorem iteration_ops (n i : Nat) (chosen : Bool) :
    (sourceOps chosen).map (Materialize.instantiateOp [("i", i), ("n", n)] (i * 700)) =
      (localOps chosen).map (ClockTranslation.operation env (2000 + i * 700)) := by
  have instantiate (gate : Bool) (base : Nat) :
      Materialize.instantiateOp [("i", i), ("n", n)] (i * 700) (operation gate base) =
        operation gate (i * 700 + base) := by cases gate <;> rfl
  have translate (gate : Bool) (base : Nat) :
      ClockTranslation.operation env (2000 + i * 700) (operation gate base) =
        operation gate (base + (2000 + i * 700)) := by cases gate <;> rfl
  have frameTime : i * 700 + 2000 = 0 + (2000 + i * 700) := by omega
  have gateTime : i * 700 + 2250 = 250 + (2000 + i * 700) := by omega
  cases chosen <;>
    simp only [sourceOps, localOps, Bool.false_eq_true, if_false, if_true, List.append_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, instantiate, translate,
      frameTime, gateTime]

def iteration_service (n i : Nat) (chosen : Bool) :
    Implementation timing env [] (loopWindow i 1) (iterationEvents n i chosen) where
  ops := (sourceOps chosen).map (Materialize.instantiateOp [("i", i), ("n", n)] (i * 700))
  reifies := reifies_map _ _ _ (by cases chosen <;> rfl)
  services := by
    rw [iteration_ops]
    have shifted := (ClockTranslation.group (2000 + i * 700) (iterationGroup chosen)).accepted
    have epoch : loopWindow i 1 =
        ClockTranslation.reservation (2000 + i * 700) ⟨0, 700, loopProfile⟩ := by
      dsimp [loopWindow, ClockTranslation.reservation]
      congr 1 <;> omega
    rw [epoch]
    exact shifted
  supported := by cases chosen <;> rfl
  factoryFits := by cases chosen <;> rfl
  timed := by cases chosen <;> rfl

theorem body_service_counted (n i : Nat) (events : List Event)
    (permitted : paths noCalls (Materialize.envOf [("i", i), ("n", n)]) (i * 700) body events) :
    ∃ service : Implementation timing env [] (loopWindow i 1) events,
      (service.ops.map (MachineContract.transferUnits env .classical)).sum = 1 := by
  rcases permitted with ⟨_, _, rfl, (rfl | rfl), rfl⟩
  · exact ⟨iteration_service n i false, rfl⟩
  · exact ⟨iteration_service n i true, rfl⟩

theorem body_service (n i : Nat) (events : List Event)
    (permitted : paths noCalls (Materialize.envOf [("i", i), ("n", n)]) (i * 700) body events) :
    Nonempty (Implementation timing env [] (loopWindow i 1) events) := by
  obtain ⟨service, _⟩ := body_service_counted n i events permitted
  exact ⟨service⟩

theorem range_service_counted (n start count : Nat) (events : List Event)
    (permitted : trips (fun i ↦ paths noCalls
      (Materialize.envOf [("i", i), ("n", n)]) (i * 700) body)
      (List.range' start count) events) :
    ∃ service : Implementation timing env [] (loopWindow start count) events,
      (service.ops.map (MachineContract.transferUnits env .classical)).sum = count := by
  apply GuardedServiceContracts.range_contract (fun i ↦ 2000 + i * 700)
    (fun _ _ order ↦ Nat.add_le_add_left (Nat.mul_le_mul_right 700 order) 2000) loopProfile _
    (fun _ count ops ↦ (ops.map (MachineContract.transferUnits env .classical)).sum = count)
    (fun _ ↦ rfl) (fun i ↦ body_service_counted n i) ?_ start count events permitted
  intro _ _ first rest firstVolume restVolume
  simp only [List.map_append, List.sum_append, firstVolume, restVolume, Nat.add_comm]

theorem range_service (n start count : Nat) (events : List Event)
    (permitted : trips (fun i ↦ paths noCalls
      (Materialize.envOf [("i", i), ("n", n)]) (i * 700) body)
      (List.range' start count) events) :
    Nonempty (Implementation timing env [] (loopWindow start count) events) := by
  obtain ⟨service, _⟩ := range_service_counted n start count events permitted
  exact ⟨service⟩

theorem loop_service_counted (n : Nat) (events : List Event)
    (permitted : paths noCalls (Materialize.envOf [("n", n)]) 0 loop events) :
    ∃ service : Implementation timing env [] (loopWindow 0 n) events,
      (service.ops.map (MachineContract.transferUnits env .classical)).sum = n := by
  apply range_service_counted n 0 n events
  simpa only [loop, paths, nexpr_eval, Time.toNs,
    Nat.zero_add, Nat.mul_one, Nat.sub_zero, List.range_eq_range',
    SystemInstrumentExpansion.env_cons] using permitted

theorem loop_service (n : Nat) (events : List Event)
    (permitted : paths noCalls (Materialize.envOf [("n", n)]) 0 loop events) :
    Nonempty (Implementation timing env [] (loopWindow 0 n) events) := by
  obtain ⟨service, _⟩ := loop_service_counted n events permitted
  exact ⟨service⟩

def prefixProfile : Profile := ⟨0, 0, 1, 2, 0, 0⟩
def programProfile : Profile := ⟨1, 0, 1, 4, 0, 0⟩
def programWindow (n : Nat) : Reservation := ⟨0, 2000 + n * 700, programProfile⟩
def supply : MachineContract.Supply := { DynamicPaths.FF.supply with qubits := 1 }

def prefix_service (n : Nat) : Implementation timing env [] ⟨0, 2000, prefixProfile⟩
    ([measured, decoded].map (fun op ↦ ⟨Materialize.envOf [("n", n)], 0, op⟩)) where
  ops := [measured, decoded]
  reifies := Reifies.cons (bindings := [("n", n)]) (offset := 0) (by rfl)
    (Reifies.cons (bindings := [("n", n)]) (offset := 0) (by rfl) Reifies.nil)
  services := by decide +kernel
  supported := by decide +kernel
  factoryFits := by decide +kernel
  timed := by decide +kernel

theorem program_service_counted (n : Nat) (events : List Event)
    (permitted : paths noCalls (Materialize.envOf [("n", n)]) 0 source.body events) :
    ∃ service : Implementation timing env [] (programWindow n) events,
      (service.ops.map (MachineContract.transferUnits env .classical)).sum = n + 2 := by
  rw [source_shape] at permitted
  obtain ⟨_, _, rfl, ⟨_, tail, rfl, permitted, rfl⟩, rfl⟩ := permitted
  obtain ⟨rest, restVolume⟩ := loop_service_counted n tail permitted
  refine ⟨GuardedServiceAssembly.sequential (prefix_service n) rest (programWindow n)
    (by dsimp [programWindow]; omega)
    (by dsimp [programWindow]; omega)
    (by dsimp [programWindow, loopWindow]; omega)
    (by dsimp [loopWindow]; omega)
    (fun axis ↦ by dsimp [programWindow]; cases axis <;> decide +kernel)
    (fun axis ↦ by dsimp [programWindow, loopWindow]; cases axis <;> decide +kernel), ?_⟩
  change (([measured, decoded] ++ rest.ops).map
    (MachineContract.transferUnits env .classical)).sum = n + 2
  rw [List.map_append, List.sum_append, restVolume]
  change 2 + n = n + 2
  omega

theorem program_service (n : Nat) (events : List Event)
    (permitted : paths noCalls (Materialize.envOf [("n", n)]) 0 source.body events) :
    Nonempty (Implementation timing env [] (programWindow n) events) := by
  obtain ⟨service, _⟩ := program_service_counted n events permitted
  exact ⟨service⟩

theorem program_capacity (axis : MachineContract.Axis) :
    programProfile.capacity axis ≤ MachineContract.capacity supply axis := by
  cases axis <;> decide +kernel

/-- A complete machine certificate and concrete-schedule deadline for every permitted trace. -/
theorem certified_path (n : Nat) (events : List Event)
    (permitted : paths noCalls (Materialize.envOf [("n", n)]) 0 source.body events) :
    ∃ ops, Reifies events ops ∧
      ∃ certificate : VerifiedResources.Certificate timing env supply [] 1
        (Materialize.asProgram ops),
        certificate.ledger.peak ≤ 1 ∧
          TextResourceAudit.completionNs timing env ops ≤ 2000 + n * 700 := by
  obtain ⟨state, returned⟩ := source_contract n _ _ ⟨rfl, rfl⟩ events permitted
  obtain ⟨service⟩ := program_service n events permitted
  obtain ⟨closed, complete⟩ := ready_closed _ _ _ returned
  exact ⟨state.ops, state.reifies,
    GuardedServiceAssembly.certify (dataWidth := 1) (bound := 1) (supply := supply)
      state service closed complete (by decide +kernel)
      program_capacity,
    state.execution.peakBound, same_completion state service⟩

theorem resource_family (n : Nat) : ResourceFamily timing env supply [] 1
    (paths noCalls (Materialize.envOf [("n", n)]) 0 source.body) := by
  intro events permitted
  obtain ⟨ops, reified, certificate, _, _⟩ := certified_path n events permitted
  exact ⟨ops, reified, ⟨certificate⟩⟩

/-- Selector traffic exists even on skipped paths. This lower bound quantifies over every
independently admitted retiming/reordering, on any supplied machine, not just the printed plan. -/
theorem every_schedule_lower_bound (n : Nat) (events : List Event)
    (permitted : paths noCalls (Materialize.envOf [("n", n)]) 0 source.body events)
    (ops : List SysOp) (reified : Reifies events ops) {machine : MachineContract.Supply}
    {program : SysProg} (candidate : VerifiedResources.Certificate timing env machine [] 1 program)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) (finish : Nat)
    (ends : TextResourceAudit.completionNs timing env candidate.ops ≤ finish) :
    1 ≤ candidate.ledger.peak ∧ (n + 2) * 1000 ≤ machine.classicalBitsPerUs * finish := by
  obtain ⟨service, volume⟩ := program_service_counted n events permitted
  have equal := SystemPathReification.unique reified service.reifies
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same .classical finish
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp ends)
  rw [equal, volume] at bound
  exact ⟨ProgramResourceBounds.data_qubit_floor candidate, bound⟩

theorem insufficient_services_refused :
    MachineContract.check timing env { supply with decoders := 0 } 1 [measured, decoded] = false ∧
    MachineContract.check timing env { supply with gates := 0 } 1 [operation true 0] = false ∧
    MachineContract.check timing env { supply with classicalBitsPerUs := 3 } 1
      [operation false 0] = false := by decide +kernel

/-- The original file's machine and program specification hold for every actual output.
All successful execution and canonical admission evidence is constructed here. -/
theorem complete_resource_spec
    (state : FormalRV.QParamPPM.Instrument.State (Matrix (Fin 4) (Fin 4) ℂ)) :
    AuthoredResourceSpec.machineBinds machineFields source timing supply = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨1, 4100⟩ ∧
    ∃ outputs : List (FormalRV.QParamPPM.Instrument.State
      (Matrix (Fin 4) (Fin 4) ℂ × List Event)),
      SystemInstrument.execute (leaf (FormalRV.Compile.SystemPhysicalInstrument.leaf
        GuardRead.arena)) [] [] 0 source.env 0 source.body (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧
        ∃ certificate : VerifiedResources.Certificate timing env supply [] 1
          (Materialize.asProgram ops), certificate.ledger.peak ≤ 1 ∧
            TextResourceAudit.completionNs timing env ops ≤ 4100 := by
  obtain ⟨outputs, traced, _⟩ := actual_source_returns 3 state
  refine ⟨authored_machine.1, authored_machine.2, outputs, traced, ?_⟩
  intro next member
  have permitted := actual_path (FormalRV.Compile.SystemPhysicalInstrument.leaf GuardRead.arena)
    (fun name _ _ _ ↦ .error (.callFuel name)) noCalls
    (fun _ _ _ _ _ impossible ↦ by cases impossible) _ _ source.body state outputs
    traced next member
  exact certified_path 3 _ permitted

#verify_clean iterationGroup
#verify_clean iteration_ops
#verify_clean iteration_service
#verify_clean body_service
#verify_clean body_service_counted
#verify_clean range_service
#verify_clean range_service_counted
#verify_clean loop_service
#verify_clean loop_service_counted
#verify_clean prefix_service
#verify_clean program_service
#verify_clean program_service_counted
#verify_clean program_capacity
#verify_clean certified_path
#verify_clean resource_family
#verify_clean every_schedule_lower_bound
#verify_clean insufficient_services_refused
#verify_clean complete_resource_spec
end FormalRV.Examples.GuardedInstrument.SymbolicStateLoop
