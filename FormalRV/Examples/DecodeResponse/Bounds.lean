import FormalRV.Examples.DecodeResponse.Admission
import FormalRV.QParamSpecSys.LowerBounds.ServiceSeparation

/-! Causality plus decoder capacity prove the sharp 5000 ns lower bound on the one-decoder
machine. With two decoders the 3000 ns causal bound is attained. Neither lower proof reads
the compiler-selected start times; both quantify over all admitted source retimings.
-/
namespace FormalRV.Examples.DecodeResponse
open FormalRV.System.SysProg FormalRV.QParamSpecSys SourceScheduleBounds
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def m0 : Fin Source.ops.length := ⟨0, by decide +kernel⟩
def d0 : Fin Source.ops.length := ⟨1, by decide +kernel⟩
def m1 : Fin Source.ops.length := ⟨2, by decide +kernel⟩
def d1 : Fin Source.ops.length := ⟨3, by decide +kernel⟩

theorem causal_ready (schedule : Retiming Source.program.env Source.ops)
    {before after : Protocol.State}
    (legal : Protocol.run Source.timing Source.program.env schedule.ops before = some after) :
    1000 ≤ schedule.starts d0 ∧ 1000 ≤ schedule.starts d1 := by
  have first := ProtocolCausalBounds.source_deadline schedule legal
    (a := m0) (b := d0) (by decide +kernel) (basis := 1) (rounds := .lit 1)
    (key := (.syndrome, 0)) rfl rfl (by decide +kernel) (by decide +kernel)
  have second := ProtocolCausalBounds.source_deadline schedule legal
    (a := m1) (b := d1) (by decide +kernel) (basis := 1) (rounds := .lit 1)
    (key := (.syndrome, 1)) rfl rfl (by decide +kernel) (by decide +kernel)
  change schedule.starts m0 + 1000 ≤ schedule.starts d0 at first
  change schedule.starts m1 + 1000 ≤ schedule.starts d1 at second
  omega

theorem completion_decoder (schedule : Retiming Source.program.env Source.ops)
    (index : Fin Source.ops.length) (decoder : index = d0 ∨ index = d1) :
    schedule.starts index + 2000 ≤
      TextResourceAudit.completionNs Source.timing Source.program.env schedule.ops := by
  have member : schedule.operation index ∈ schedule.ops := List.mem_map.mpr
    ⟨index, schedule.complete.mem_iff.mpr (List.mem_finRange index), rfl⟩
  have result := SourceScheduleBounds.completion_member Source.timing Source.program.env member
  rcases decoder with rfl | rfl <;> exact result

theorem queued_lower (schedule : Retiming Source.program.env Source.ops)
    {body : SysProg} (candidate : VerifiedResources.Certificate Source.timing Source.program.env
      Source.supply [] 2 body) (same : candidate.ops = schedule.ops) :
    2 ≤ candidate.ledger.peak ∧
      5000 ≤ TextResourceAudit.completionNs Source.timing Source.program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  rw [same]
  cases runEq : Protocol.run Source.timing Source.program.env candidate.ops
      (Protocol.initial []) with
  | none =>
    have accepted := candidate.protocol
    simp [Protocol.check, candidate.exactTrace, runEq] at accepted
  | some after =>
    have ready := causal_ready schedule (by simpa only [same] using runEq)
    let weight := MachineContract.weight Source.timing Source.program.env .decoders
      (extra := VerifiedResources.factoryDemand [])
    have fits : ∀ time, Laws.loadAt weight
        (MachineContract.traceWindows Source.timing Source.program.env
          ((List.finRange Source.ops.length).map schedule.operation)) time ≤ 1 := by
      intro time
      have bound := VerifiedResources.services_fit candidate .decoders time
      rw [same, ServiceSeparation.retiming_load schedule] at bound
      exact bound
    have pair : [schedule.operation d0, schedule.operation d1].Sublist
        ((List.finRange Source.ops.length).map schedule.operation) :=
      (show [d0, d1].Sublist (List.finRange Source.ops.length) by decide +kernel).map _
    have separated := ServiceSeparation.exclusive_pair pair weight 1 fits
      (by change 1 < 1 + 1; decide +kernel)
      (by change 0 < 2000; decide +kernel) (by change 0 < 2000; decide +kernel)
    change schedule.starts d0 + 2000 ≤ schedule.starts d1 ∨
      schedule.starts d1 + 2000 ≤ schedule.starts d0 at separated
    have first := completion_decoder schedule d0 (Or.inl rfl)
    have second := completion_decoder schedule d1 (Or.inr rfl)
    omega

theorem parallel_lower (schedule : Retiming Source.program.env Source.ops)
    {before after : Protocol.State}
    (legal : Protocol.run Source.timing Source.program.env schedule.ops before = some after) :
    3000 ≤ TextResourceAudit.completionNs Source.timing Source.program.env schedule.ops := by
  have ready := (causal_ready schedule legal).1
  have finished := completion_decoder schedule d0 (Or.inl rfl)
  omega

theorem declared_bounds :
    DeclaredLowerBounds.readLower Queued.specFields = some ⟨2, 5000⟩ ∧
    DeclaredLowerBounds.readLower Parallel.specFields = some ⟨2, 3000⟩ ∧
    Queued.budget.runtimeNs = 5000 ∧ Parallel.budget.runtimeNs = 3000 := by decide +kernel

theorem machine_binding : Source.timing = Queued.timing ∧ Source.timing = Parallel.timing ∧
    Source.program.env = Queued.program.env ∧ Source.program.env = Parallel.program.env ∧
    Source.supply = Queued.supply ∧ Queued.supply.decoders = 1 ∧
    Parallel.supply.decoders = 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#verify_clean causal_ready
#verify_clean completion_decoder
#verify_clean queued_lower
#verify_clean parallel_lower
#verify_clean declared_bounds
#verify_clean machine_binding
end FormalRV.Examples.DecodeResponse
