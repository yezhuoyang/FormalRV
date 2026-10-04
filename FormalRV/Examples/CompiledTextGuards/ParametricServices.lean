import FormalRV.Examples.CompiledTextGuards.ParametricState
import FormalRV.QParamSpecSys.Services.BandwidthVolume

/-! Quantified service contracts carry mandatory decoder work and actual classical traffic.
The same local service proof is translated to every iteration. Whole-window reservations
compose through existing range/sequence rules; record SSA and declarations travel as facts
about those exact operations. Optional conditional-frame traffic is never counted as mandatory.
-/
namespace FormalRV.Examples.CompiledTextGuards.ParametricServices
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open SystemInstrumentPaths SystemInstrumentTrace GadgetServices GuardedServiceAssembly
open Quantum WholeQuantum ParametricPaths ParametricState
set_option maxRecDepth 5000

def profile (slower : Bool) : Profile := ⟨0, 0, 1, if slower then 3 else 8, 0, 0⟩
def window (slower : Bool) (first last : Nat) : Reservation := ⟨first, last, profile slower⟩

def leadGroup (slower chosen : Bool) :
    CertifiedGroup (timing slower) fixedEnv (VerifiedResources.factoryDemand []) :=
  ⟨window slower 0 (boundary slower 0), ResourcePaths.lead slower chosen,
    by cases slower <;> cases chosen <;> decide +kernel⟩

def tripGroup (slower chosen : Bool) :
    CertifiedGroup (timing slower) fixedEnv (VerifiedResources.factoryDemand []) :=
  ⟨window slower (boundary slower 0) (boundary slower 1), ResourcePaths.trip slower chosen,
    by cases slower <;> cases chosen <;> decide +kernel⟩

def lead_service (slower : Bool) (n : Nat) (chosen : Bool) :
    Implementation (timing slower) fixedEnv [] (window slower 0 (boundary slower 0))
      (leadEvents slower n chosen) where
  ops := ResourcePaths.lead slower chosen
  reifies := lead_reifies slower n chosen
  services := (leadGroup slower chosen).accepted
  supported := by cases chosen <;> rfl
  factoryFits := by cases chosen <;> rfl
  timed := by cases slower <;> cases chosen <;> rfl

def trip_service (slower : Bool) (n i : Nat) (chosen : Bool) :
    Implementation (timing slower) fixedEnv []
      (window slower (boundary slower i) (boundary slower (i + 1)))
      (tripEvents slower n i chosen) where
  ops := tripOps slower i chosen
  reifies := trip_reifies slower n i chosen
  services := by
    have shifted := (ClockTranslation.group (epoch slower i) (tripGroup slower chosen)).accepted
    simpa only [ClockTranslation.group, ClockTranslation.reservation, tripGroup, window,
      tripOps, boundary, epoch, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add,
      Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using shifted
  supported := by cases chosen <;> rfl
  factoryFits := by cases chosen <;> rfl
  timed := by cases slower <;> cases chosen <;> rfl

def Facts (slower : Bool) (decoderWork bits : Nat) (written : List Protocol.RecordKey)
    (ops : List SysOp) : Prop :=
  ProgramResourceBounds.work (timing slower) fixedEnv [] .decoders ops = decoderWork ∧
    bits ≤ (ops.map (MachineContract.transferUnits fixedEnv .classical)).sum ∧
    WholeTraceSSA.allocations fixedEnv ops = [] ∧ ProtocolSSA.writes fixedEnv ops = written ∧
    ops.all (VerifiedResources.withinDeclarations fixedEnv Resources.totals) = true

theorem lead_facts (slower chosen : Bool) :
    Facts slower (timing slower).decoderLatencyNs 7 [(.c, 0), (.c, 1)]
      (ResourcePaths.lead slower chosen) := by
  unfold Facts
  rw [timing_table]
  cases slower <;> cases chosen <;> decide +kernel

theorem trip_facts (slower : Bool) (i : Nat) (chosen : Bool) :
    Facts slower 0 1 [] (tripOps slower i chosen) := by
  unfold Facts
  rw [timing_table]
  cases slower <;> cases chosen <;>
    exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le _), rfl, rfl, rfl⟩

theorem facts_append (slower : Bool) (da db ba bb : Nat) (wa wb : List Protocol.RecordKey)
    (a b : List SysOp) (ha : Facts slower da ba wa a) (hb : Facts slower db bb wb b) :
    Facts slower (da + db) (ba + bb) (wa ++ wb) (a ++ b) := by
  rcases ha with ⟨daEq, baLe, aq, aw, ab⟩
  rcases hb with ⟨dbEq, bbLe, bq, bw, bd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ProgramResourceBounds.work, List.map_append, List.sum_append] using
      congrArg₂ Nat.add daEq dbEq
  · simpa only [List.map_append, List.sum_append] using Nat.add_le_add baLe bbLe
  · simp only [WholeTraceSSA.allocations, List.flatMap_append] at aq bq ⊢
    rw [aq, bq, List.nil_append]
  · simp only [ProtocolSSA.writes, List.flatMap_append] at aw bw ⊢
    rw [aw, bw]
  · simp only [List.all_append, ab, bd, Bool.and_self]

theorem lead_contract (slower : Bool) (n : Nat) :
    GuardedServiceContracts.Contract (timing slower) fixedEnv []
      (window slower 0 (boundary slower 0)) (leadLanguage slower n)
      (Facts slower (timing slower).decoderLatencyNs 7 [(.c, 0), (.c, 1)]) := by
  rintro trace ⟨chosen, rfl⟩
  exact ⟨lead_service slower n chosen, lead_facts slower chosen⟩

theorem trip_contract (slower : Bool) (n i : Nat) :
    GuardedServiceContracts.Contract (timing slower) fixedEnv []
      (window slower (boundary slower i) (boundary slower (i + 1)))
      (tripLanguage slower n i) (Facts slower 0 1 []) := by
  rintro trace ⟨chosen, rfl⟩
  exact ⟨trip_service slower n i chosen, trip_facts slower i chosen⟩

theorem loop_contract (slower : Bool) (n : Nat) :
    GuardedServiceContracts.Contract (timing slower) fixedEnv []
      (window slower (boundary slower 0) (boundary slower n))
      (trips (tripLanguage slower n) (List.range n)) (Facts slower 0 n []) := by
  have composed := GuardedServiceContracts.range_contract (boundary slower) (boundary_mono slower)
    (profile slower) (tripLanguage slower n) (fun _ count ↦ Facts slower 0 count [])
    (fun _ ↦ ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)
    (trip_contract slower n)
    (fun _ count first rest a b ↦ by
      simpa only [Nat.zero_add, Nat.add_comm 1, List.nil_append] using
        facts_append slower 0 0 1 count [] [] first rest a b) 0 n
  simpa only [GuardedServiceContracts.window, window, Nat.zero_add, ← List.range_eq_range']
    using composed

theorem program_contract (slower : Bool) (n : Nat) :
    GuardedServiceContracts.Contract (timing slower) fixedEnv []
      (window slower 0 (boundary slower n)) (programLanguage slower n)
      (Facts slower (timing slower).decoderLatencyNs (7 + n) [(.c, 0), (.c, 1)]) := by
  apply GuardedServiceContracts.sequence_contract (lead_contract slower n) (loop_contract slower n)
  · exact Nat.zero_le _
  · exact ⟨Nat.le_refl _, boundary_mono slower (Nat.zero_le n)⟩
  · exact ⟨Nat.zero_le _, Nat.le_refl _⟩
  · exact Nat.le_refl _
  · exact fun _ ↦ Nat.le_refl _
  · exact fun _ ↦ Nat.le_refl _
  · intro a b ha hb
    simpa only [Nat.add_zero, List.append_nil] using
      facts_append slower _ 0 7 n _ [] a b ha hb

theorem profile_fits (slower : Bool) (axis : MachineContract.Axis) :
    (profile slower).capacity axis ≤ MachineContract.capacity (Resources.supply slower) axis := by
  cases slower <;> cases axis <;> decide +kernel

#verify_clean leadGroup
#verify_clean tripGroup
#verify_clean lead_service
#verify_clean trip_service
#verify_clean lead_facts
#verify_clean trip_facts
#verify_clean facts_append
#verify_clean lead_contract
#verify_clean trip_contract
#verify_clean loop_contract
#verify_clean program_contract
#verify_clean profile_fits
end FormalRV.Examples.CompiledTextGuards.ParametricServices
