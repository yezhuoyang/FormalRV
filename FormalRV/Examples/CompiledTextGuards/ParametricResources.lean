import FormalRV.Examples.CompiledTextGuards.ParametricServices
import FormalRV.QParamSpecSys.Instrument.SystemPathChoices
import FormalRV.QParamSpecSys.SSA.CompositionalSSA

/-! A canonical resource certificate for every loop count and every source path. Local state
and service contracts are joined by exact reification. No exponential path enumeration or
whole-program checker invocation is used. Lower bounds preserve the mandatory decoder work
and the source's actual classical traffic under arbitrary admitted reordering and retiming. -/
namespace FormalRV.Examples.CompiledTextGuards.ParametricResources
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open SystemInstrumentPaths SystemInstrumentTrace Quantum WholeQuantum ParametricPaths

theorem certified_path (slower : Bool) (n : Nat) (events : List Event)
    (permitted : programLanguage slower n events) :
    ∃ ops, Reifies events ops ∧
      ∃ cert : VerifiedResources.Certificate (timing slower) fixedEnv (Resources.supply slower)
          [] 1 (Materialize.asProgram ops), cert.ops = ops ∧ cert.ledger.peak = 1 ∧
        TextResourceAudit.completionNs (timing slower) fixedEnv ops ≤ boundary slower n ∧
        ParametricServices.Facts slower (timing slower).decoderLatencyNs (7 + n)
          [(.c, 0), (.c, 1)] ops := by
  obtain ⟨state, returned⟩ := ParametricState.program_contract slower n _ _ ⟨rfl, rfl⟩
    events permitted
  obtain ⟨service, facts⟩ := ParametricServices.program_contract slower n events permitted
  obtain ⟨closed, complete⟩ := ParametricState.ready_closed slower _ _ _ returned
  let cert := GuardedServiceAssembly.certify state service closed complete
    (show 1 ≤ (Resources.supply slower).qubits from Nat.le_refl _)
    (ParametricServices.profile_fits slower)
  have peak : cert.ledger.peak = 1 := Nat.le_antisymm state.execution.peakBound
    (ProgramResourceBounds.data_qubit_floor cert)
  have same := SystemPathReification.unique state.reifies service.reifies
  refine ⟨state.ops, state.reifies, cert, rfl, peak,
    GuardedServiceAssembly.same_completion state service, ?_⟩
  rwa [same]

theorem ssa (slower : Bool) (n : Nat) (ops : List SysOp)
    (facts : ParametricServices.Facts slower (timing slower).decoderLatencyNs (7 + n)
      [(.c, 0), (.c, 1)] ops) : WholeTraceSSA.check fixedEnv ops = true := by
  apply WholeTraceSSA.of_histories
  · rw [facts.2.2.1]
    exact .nil
  · rw [facts.2.2.2.1]
    decide +kernel

theorem every_schedule (slower : Bool) (n : Nat) (ops : List SysOp)
    (facts : ParametricServices.Facts slower (timing slower).decoderLatencyNs (7 + n)
      [(.c, 0), (.c, 1)] ops) {body : SysProg}
    (candidate : VerifiedResources.Certificate (timing slower) fixedEnv (Resources.supply slower)
      [] 1 body) (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    1 ≤ candidate.ledger.peak ∧
      (timing slower).decoderLatencyNs ≤
        TextResourceAudit.completionNs (timing slower) fixedEnv candidate.ops ∧
      (7 + n) * 1000 ≤ (Resources.supply slower).classicalBitsPerUs *
        TextResourceAudit.completionNs (timing slower) fixedEnv candidate.ops := by
  have ends := (TextResourceAudit.completion_le_iff (timing slower) fixedEnv candidate.ops _).mp
    (Nat.le_refl _)
  have decoder := ProgramResourceBounds.every_schedule_work_floor ops candidate same .decoders _ ends
  have traffic := MachineContract.every_schedule_transfer_floor ops candidate same .classical _ ends
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_, ?_⟩
  · simpa only [facts.1, MachineContract.capacity, Resources.supply, Nat.one_mul] using decoder
  · exact (Nat.mul_le_mul_right 1000 facts.2.1).trans traffic

theorem resource_family (slower : Bool) (n : Nat) :
    ResourceFamily (timing slower) fixedEnv (Resources.supply slower) [] 1
      (paths ResourcePaths.noCalls (environment n) 0 (inputFile slower).body) := by
  rw [actual_paths]
  intro events permitted
  obtain ⟨ops, image, cert, _⟩ := certified_path slower n events permitted
  exact ⟨ops, image, ⟨cert⟩⟩

def skipped (slower : Bool) (n : Nat) : List Event := leadEvents slower n false ++
  (List.range n).flatMap (fun i ↦ tripEvents slower n i false)

theorem skipped_permitted (slower : Bool) (n : Nat) : programLanguage slower n (skipped slower n) := by
  refine ⟨_, _, ⟨false, rfl⟩, ?_, rfl⟩
  apply SystemPathChoices.trips_selected
  exact fun _ _ ↦ ⟨false, rfl⟩

theorem domain_nonempty (slower : Bool) (n : Nat) :
    ∃ ops, Reifies (skipped slower n) ops ∧
      Nonempty (VerifiedResources.Certificate (timing slower) fixedEnv (Resources.supply slower)
        [] 1 (Materialize.asProgram ops)) := by
  obtain ⟨ops, image, cert, _⟩ := certified_path slower n _ (skipped_permitted slower n)
  exact ⟨ops, image, ⟨cert⟩⟩

theorem authored_point (slower : Bool) :
    boundary slower 2 = (Resources.upper slower).runtimeNs ∧
      (timing slower).decoderLatencyNs = (Resources.lower slower).runtimeNs := by
  cases slower <;> decide +kernel

#verify_clean certified_path
#verify_clean ssa
#verify_clean every_schedule
#verify_clean resource_family
#verify_clean skipped_permitted
#verify_clean domain_nonempty
#verify_clean authored_point
end FormalRV.Examples.CompiledTextGuards.ParametricResources
