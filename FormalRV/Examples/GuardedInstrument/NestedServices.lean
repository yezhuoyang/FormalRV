import FormalRV.Examples.GuardedInstrument.NestedState
import FormalRV.QParamSpecSys.Guarded.GuardedServiceContracts
import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.Services.BandwidthVolume

/-! A local service proof is reused under record renaming and time translation, then composed
twice through quantified range contracts. The exact trace carries decoder work and classical
transfer volume; branch-dependent gates never become mandatory work. -/
namespace FormalRV.Examples.GuardedInstrument.NestedServices
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric FormalRV.Compile
open SystemInstrumentPaths SystemInstrumentTrace GadgetServices GuardedServiceAssembly
open NestedState
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def profile : Profile := ⟨1, 0, 1, 4, 0, 0⟩
def window (time duration : Nat) : Reservation := ⟨time, time + duration, profile⟩

def baseGroup (chosen : Bool) : CertifiedGroup timing env (VerifiedResources.factoryDemand []) :=
  ⟨window 0 2000, ops 0 0 chosen, by cases chosen <;> decide +kernel⟩

def shift (base : Nat) : IdentityTransport.Renaming :=
  .ofIndices (fun _ i ↦ i) (fun _ i ↦ i + base)
    (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ Nat.add_right_cancel h)

theorem images (base : Nat) (chosen : Bool) :
    List.Forall₂ (IdentityTransport.OpImage (shift base) env env)
      (ops 0 0 chosen) (ops base 0 chosen) := by
  cases chosen <;> repeat' constructor
  all_goals
    simp [NestedState.measure, decode, selector, pulse, SystemGuardRead.operation,
      shift, IdentityTransport.Renaming.ofIndices, Time.toNs, nexpr_eval,
      Materialize.kindExprs, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
      Lifetimes.allocationKeys, Lifetimes.releasedKeys, Lifetimes.workspaceKeys,
      Lifetimes.shapeOK, Lifetimes.validSites, Lifetimes.unique, Site.dataAt,
      Protocol.recordKeys, Protocol.bandKeys, Protocol.bandsValid, RecordBand.lenOf]

def renamedGroup (base : Nat) (chosen : Bool) :
    CertifiedGroup timing env (VerifiedResources.factoryDemand []) :=
  IdentityTransport.group (shift base) timing [] (baseGroup chosen) (ops base 0 chosen)
    (images base chosen)

theorem shifted_ops (base time : Nat) (chosen : Bool) :
    ops base time chosen = (ops base 0 chosen).map (ClockTranslation.operation env time) := by
  cases chosen <;>
    simp [ops, NestedState.measure, decode, selector, pulse, SystemGuardRead.operation,
      ClockTranslation.operation, Time.toNs, nexpr_eval, Nat.add_comm]

def service (n base time : Nat) (chosen : Bool) :
    Implementation timing env [] (window time 2000) (events n base time chosen) where
  ops := ops base time chosen
  reifies := NestedState.reifies n base time chosen
  services := by
    rw [shifted_ops]
    have shifted := (ClockTranslation.group time (renamedGroup base chosen)).accepted
    simpa only [renamedGroup, IdentityTransport.group, baseGroup, ClockTranslation.group,
      ClockTranslation.reservation, window, Nat.zero_add, Nat.add_comm] using shifted
  supported := by cases chosen <;> rfl
  factoryFits := by cases chosen <;> rfl
  timed := by cases chosen <;> rfl

def Facts (count : Nat) (trace : List SysOp) : Prop :=
  (trace.map (MachineContract.transferUnits env .classical)).sum = 3 * count ∧
    ProgramResourceBounds.work timing env [] .decoders trace = 1000 * count

theorem local_facts (base time : Nat) (chosen : Bool) : Facts 1 (ops base time chosen) := by
  cases chosen <;>
    simp [Facts, ops, NestedState.measure, decode, selector, pulse, SystemGuardRead.operation,
      MachineContract.transferUnits, bandBits, RecordBand.lenOf, nexpr_eval,
      ProgramResourceBounds.work, MachineContract.weight, wDecodeAt, wDecode,
      VerifiedResources.factoryDemand, VerifiedResources.factoryFor, opHoldNsAt, opHoldNs, timing]

theorem facts_append (a b : Nat) (first rest : List SysOp)
    (left : Facts a first) (right : Facts b rest) : Facts (a + b) (first ++ rest) := by
  constructor
  · simp only [List.map_append, List.sum_append, left.1, right.1, Nat.mul_add]
  · simpa only [ProgramResourceBounds.work, List.map_append, List.sum_append, Nat.mul_add] using
      congrArg₂ Nat.add left.2 right.2

theorem sense_service (n base time : Nat) :
    GuardedServiceContracts.Contract timing env [] (window time 2000)
      (senseLanguage n base time) (Facts 1) := by
  intro trace permitted
  obtain ⟨chosen, rfl⟩ := sense_paths n base time trace permitted
  exact ⟨service n base time chosen, local_facts base time chosen⟩

theorem batch_service (n base time : Nat) :
    GuardedServiceContracts.Contract timing env [] (window time 4000)
      (batchLanguage n base time) (Facts 2) := by
  have step (j : Nat) : GuardedServiceContracts.Contract timing env []
      (GuardedServiceContracts.window (fun j ↦ time + j * 2000) profile j 1)
      (senseLanguage n (base + j) (time + j * 2000)) (Facts 1) := by
    simpa only [GuardedServiceContracts.window, window, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      using sense_service n (base + j) (time + j * 2000)
  have composed := GuardedServiceContracts.range_contract (fun j ↦ time + j * 2000)
    (fun _ _ h ↦ Nat.add_le_add_left (Nat.mul_le_mul_right 2000 h) time) profile _
    (fun _ count ↦ Facts count) (fun _ ↦ ⟨rfl, rfl⟩) step
    (fun _ count first rest a b ↦ by
      simpa [Nat.add_comm] using facts_append 1 count first rest a b) 0 2
  simpa only [batchLanguage, List.range_eq_range', window, GuardedServiceContracts.window,
    Nat.add_zero, Nat.zero_mul] using composed

/-- The caller only needs the two-call batch contract and its exact exported work. -/
theorem program_service (n : Nat) :
    GuardedServiceContracts.Contract timing env [] (window 0 (4000 * n))
      (programLanguage n) (Facts (2 * n)) := by
  have step (i : Nat) : GuardedServiceContracts.Contract timing env []
      (GuardedServiceContracts.window (fun i ↦ 4000 * i) profile i 1)
      (batchLanguage n (2 * i) (4000 * i)) (Facts 2) := by
    simpa only [GuardedServiceContracts.window, window, Nat.mul_add, Nat.mul_one]
      using batch_service n (2 * i) (4000 * i)
  have composed := GuardedServiceContracts.range_contract (fun i ↦ 4000 * i)
    (fun _ _ h ↦ Nat.mul_le_mul_left 4000 h) profile _
    (fun _ count ↦ Facts (2 * count)) (fun _ ↦ ⟨rfl, rfl⟩) step
    (fun _ count first rest a b ↦ by
      simpa [Nat.mul_add, Nat.add_comm] using facts_append 2 (2 * count) first rest a b) 0 n
  simpa only [programLanguage, List.range_eq_range', window, GuardedServiceContracts.window,
    Nat.zero_add, Nat.mul_zero] using composed

#verify_clean baseGroup
#verify_clean images
#verify_clean renamedGroup
#verify_clean shifted_ops
#verify_clean service
#verify_clean local_facts
#verify_clean facts_append
#verify_clean sense_service
#verify_clean batch_service
#verify_clean program_service
end FormalRV.Examples.GuardedInstrument.NestedServices
