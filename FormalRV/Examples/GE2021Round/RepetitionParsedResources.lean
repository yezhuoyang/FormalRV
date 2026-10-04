import FormalRV.Examples.GE2021Round.RepetitionSource
import FormalRV.Examples.GE2021Round.RepetitionSSA
import FormalRV.Examples.GE2021Round.RepetitionBounds
import FormalRV.QParamSpecSys.Normalization.NormalizedResourceCertificate
import FormalRV.QParamSpecSys.Closed.ClosedEnvironmentResources

/-! Resource and SSA theorems for the exact arithmetic-retaining expansion of the
authored parametric source, in its actual caller environment. Both bounds concern this
same instruction family. This is a component certificate, not a whole Shor theorem. -/
namespace FormalRV.Examples.GE2021Round.RepetitionParsedResources
open FormalRV.System.SysProg QParamSpecSys Resource
open RepetitionSource (file ops)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem certified (n : Nat) (positive : 0 < n) :
    ∃ result : VerifiedResources.Certificate timing (file n).env supply [] 729
        (Materialize.asProgram (ops n)),
      result.ops = ops n ∧ result.ledger.peak ≤ 1358 ∧
      AuthoredResourceSpec.Budget.check ⟨1358, RepetitionServices.finish n⟩ result = true := by
  obtain ⟨saved, same, peak, accepted⟩ := RepetitionResource.certified n positive
  have normalized : NormalizedResourceCertificate.operations program.env (ops n) = saved.ops :=
    (RepetitionSource.normalized n).trans same.symm
  let restored := NormalizedResourceCertificate.restore saved (ops n) normalized
  let result := ClosedEnvironmentResources.certificate program.env (file n).env restored
    (RepetitionSource.closed n)
  refine ⟨result, rfl, peak, ?_⟩
  rw [ClosedEnvironmentResources.budget]
  exact NormalizedResourceCertificate.budget saved (ops n) normalized _ accepted

theorem ssa (n : Nat) (positive : 0 < n) :
    WholeTraceSSA.check (file n).env (ops n) = true := by
  have saved : WholeTraceSSA.check program.env (ops n) = true := by
    apply NormalizedResourceCertificate.ssa
    rw [show NormalizedResourceCertificate.operations program.env (ops n) =
      RepetitionServices.operations n from RepetitionSource.normalized n]
    exact RepetitionSSA.checked n positive
  exact WholeTraceSSA.transported_checked
    (ClosedOperationEnvironment.images program.env (file n).env (ops n)
      (RepetitionSource.closed n)) saved

theorem routing_work (n : Nat) :
    ProgramResourceBounds.work timing (file n).env [] .routing (ops n) = 4212000 * n := by
  rw [ServiceWorkTransport.image
    (ClosedOperationEnvironment.images program.env (file n).env (ops n)
      (RepetitionSource.closed n))]
  rw [NormalizedResourceCertificate.work,
    show NormalizedResourceCertificate.operations program.env (ops n) =
      RepetitionServices.operations n from RepetitionSource.normalized n]
  exact RepetitionResource.routing_work n

theorem lower_every_machine (n : Nat) {body : SysProg} {machine : MachineContract.Supply}
    (candidate : VerifiedResources.Certificate timing (file n).env machine [] 729 body)
    (same : ProgramResourceBounds.SameInstructions (ops n) candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      4212000 * n ≤ machine.routedQubitsPerUs *
        TextResourceAudit.completionNs timing (file n).env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have lower := ServiceWorkReuse.every_machine_schedule same candidate.capacity .routing
  rw [routing_work] at lower
  exact lower

theorem lower (n : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate timing (file n).env supply [] 729 body)
    (same : ProgramResourceBounds.SameInstructions (ops n) candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      351000 * n ≤ TextResourceAudit.completionNs timing (file n).env candidate.ops := by
  obtain ⟨peak, time⟩ := lower_every_machine n candidate same
  refine ⟨peak, ?_⟩
  change 4212000 * n ≤ 12 * TextResourceAudit.completionNs timing (file n).env candidate.ops at time
  omega

theorem source_and_bounds (n : Nat) (positive : 0 < n) :
    ∃ result : VerifiedResources.Certificate timing (file n).env supply [] 729
        (Materialize.asProgram (ops n)),
      Materialize.Expands (file n).gadgets (file n).witness [] [] 0 (file n).body result.ops ∧
      WholeTraceSSA.check (file n).env result.ops = true ∧
      ∃ budget, AuthoredResourceSpec.readBudget (RepetitionInput.fields n) = some budget ∧
        budget.check result = true ∧
        729 ≤ result.ledger.peak ∧
        351000 * n ≤ TextResourceAudit.completionNs timing (file n).env result.ops := by
  obtain ⟨result, same, _, accepted⟩ := certified n positive
  have realized := lower n result (by rw [same]; exact List.Perm.refl _)
  refine ⟨result, ?_, ?_, ⟨1358, RepetitionServices.finish n⟩,
    RepetitionBounds.written_budget n, accepted, realized⟩
  · rw [same]; exact RepetitionSource.source n
  · rw [same]; exact ssa n positive

theorem machine_bound (n : Nat) : AuthoredResourceSpec.machineBinds
    RepetitionInput.machineFields (file n) timing supply = true :=
  RepetitionInput.machine_bound

#verify_clean certified
#verify_clean ssa
#verify_clean routing_work
#verify_clean lower_every_machine
#verify_clean lower
#verify_clean source_and_bounds
#verify_clean machine_bound
end FormalRV.Examples.GE2021Round.RepetitionParsedResources
