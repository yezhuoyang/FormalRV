import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedMemory
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedStatic

/-! Canonical physical resource certificates for arbitrarily many repeated extraction/decoder
bodies, with actual memory/protocol execution and machine service admission on the same trace.
Parsed-loop expansion and opaque source-call reservations remain distinct caller obligations. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds Surface25RepeatedProtocol
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

noncomputable def execution (n : Nat) : ExecutionComposition.Certificate timing program.env
    (operations n) (Lifetimes.initial (VerifiedResources.dataInputs 625)) (Protocol.initial []) 1133 where
  memoryAfter := Surface25RepeatedMemory.ledger n
  protocolAfter := history n
  lifetime := Surface25RepeatedMemory.lifetime n
  protocol := run n
  peakBound := by rw [Surface25RepeatedMemory.exact_peak]; split <;> decide

theorem returned (n : Nat) : VerifiedResources.closed (execution n).memoryAfter = true := by
  have keys : ((Surface25RepeatedMemory.ledger n).live.map Lifetimes.Lease.key).all
      (fun key ↦ key.1 == .data) = true := by
    rw [Surface25RepeatedMemory.returns]
    simp [Surface25RepeatedMemory.inputs, VerifiedResources.dataInputs, List.all_map]
  simpa only [VerifiedResources.closed, List.all_map, Function.comp_def] using keys

noncomputable def region (n : Nat) : VerifiedResources.Certificate timing program.env supply
    factories 625 (Materialize.asProgram (operations n)) :=
  ExecutionComposition.verified (execution n)
    (Surface25RepeatedStatic.supported n) (Surface25RepeatedStatic.factory_contracts n)
    (returned n) (complete n) (Surface25RepeatedServices.machine_check n)

theorem exact_peak (n : Nat) : (region n).ledger.peak = if n = 0 then 625 else 1133 :=
  Surface25RepeatedMemory.exact_peak n

theorem positive_peak (n : Nat) (positive : 0 < n) : (region n).ledger.peak = 1133 := by
  rw [exact_peak, if_neg (Nat.ne_of_gt positive)]

theorem upper (n : Nat) : (region n).ledger.peak ≤ 1133 ∧
    TextResourceAudit.completionNs timing program.env (region n).ops ≤ 212175 * n :=
  ⟨(execution n).peakBound, Surface25RepeatedServices.deadline n⟩

theorem all_services (n : Nat) (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env (region n).ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit (region n) axis time

theorem ssa (n : Nat) : WholeTraceSSA.check program.env (region n).ops = true :=
  Surface25RepeatedStatic.ssa n

theorem every_schedule (n : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 625 body)
    (same : ProgramResourceBounds.SameInstructions (operations n) candidate.ops) :
    625 ≤ candidate.ledger.peak ∧
      189000 * n ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  Surface25RepeatedLowerBounds.every_full_schedule n candidate same

/-- The real full physical certificate witnesses the schedule-independent lower-bound domain. -/
theorem lower_domain_nonempty (n : Nat) :
    625 ≤ (region n).ledger.peak ∧
      189000 * n ≤ TextResourceAudit.completionNs timing program.env (region n).ops :=
  every_schedule n (region n) (List.Perm.refl _)

theorem every_prefix (n : Nat) {front rest : List SysOp}
    (partition : operations n = front ++ rest) : ∃ middle,
    Lifetimes.run timing program.env front (Lifetimes.initial (VerifiedResources.dataInputs 625)) =
      some middle ∧ middle.live.length ≤ 1133 := by
  have full := Surface25RepeatedMemory.lifetime n
  rw [partition] at full
  have split := full
  rw [Lifetimes.run_append] at split
  obtain ⟨middle, ran, _⟩ := Option.bind_eq_some_iff.mp split
  exact ⟨middle, ran, (Lifetimes.prefix_live_le_final_peak
    (Lifetimes.initial_live_le_peak _) ran full).trans (upper n).1⟩

/-- The exact peak is attained by a real allocation state, not only recorded as an upper limit. -/
theorem peak_attained (n : Nat) (positive : 0 < n) : ∃ front rest middle,
    operations n = front ++ rest ∧
    Lifetimes.run timing program.env front (Lifetimes.initial (VerifiedResources.dataInputs 625)) =
      some middle ∧ middle.live.length = 1133 := by
  rcases Lifetimes.run_peak_attained (region n).lifetime with same | ⟨front, rest, middle, eq, ran, peak⟩
  · rw [positive_peak n positive] at same
    change 1133 = 625 at same
    omega
  · exact ⟨front, rest, middle, eq, ran, peak.symm.trans (positive_peak n positive)⟩

#verify_clean execution
#verify_clean returned
#verify_clean region
#verify_clean exact_peak
#verify_clean positive_peak
#verify_clean upper
#verify_clean all_services
#verify_clean ssa
#verify_clean every_schedule
#verify_clean lower_domain_nonempty
#verify_clean every_prefix
#verify_clean peak_attained
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedResources
