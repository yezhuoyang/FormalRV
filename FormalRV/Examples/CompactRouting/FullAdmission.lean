import FormalRV.Examples.CompactRouting.ScopedOwnership
import FormalRV.QParamSpecSys.Closed.ClosedEnvironmentResources
import FormalRV.QParamSpecSys.Materialize.MaterializeCompleteness

/-! Full canonical VM admission for every count of both actual compact compiler outputs.
The constructed upper schedule and the schedule-independent lower bound are bound to the
same written machine and program specifications. No expanded resource interpreter is run.
-/
namespace FormalRV.Examples.CompactRouting.FullAdmission
open QParamSpecSys FormalRV.System.SysProg Materialize AllCounts SourceLink
open FormalRV.QParamSys.Parser
open ScopedSourceAdmission (file)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

def machine (limited : Bool) := if limited then slow.machineFields else fast.machineFields
def totals : Totals := ⟨.lit 4, .lit 0, .lit 0, .lit 0⟩

theorem trace_closed (limited : Bool) (n : Nat) :
    (trace limited n).all (opClosed []) = true :=
  SourceEnvironmentLayout.expanded_closed (source_expands limited n)

theorem actual_physical (limited : Bool) (n : Nat) :
    ∃ result : VerifiedResources.Certificate timing (file limited n).env (supply limited) [] 4
        (Materialize.asProgram (trace limited n)), result.ops = trace limited n ∧
      AuthoredResourceSpec.Budget.check ⟨4, n * period limited⟩ result = true := by
  obtain ⟨saved, same, accepted⟩ := physical_upper limited n
  have closed : saved.ops.all (opClosed []) = true := by rw [same]; exact trace_closed limited n
  refine ⟨ClosedEnvironmentResources.certificate env (file limited n).env saved closed, same, ?_⟩
  rw [ClosedEnvironmentResources.budget]
  exact accepted

theorem declarations (limited : Bool) (n : Nat) :
    (trace limited n).all (VerifiedResources.withinDeclarations (file limited n).env totals) =
      true := by
  simp only [trace, List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i inside
  cases limited <;> rfl

theorem actual_ssa (limited : Bool) (n : Nat) :
    WholeTraceSSA.check (file limited n).env (trace limited n) = true :=
  WholeTraceSSA.transported_checked
    (ClosedOperationEnvironment.images env (file limited n).env _ (trace_closed limited n))
    (AllCounts.ssa limited n)

theorem certified (limited : Bool) (n : Nat) :
    Nonempty (VMResources.Certificate (machine limited) (fields limited n) (file limited n)) := by
  obtain ⟨region, same, accepted⟩ := actual_physical limited n
  obtain ⟨fuel, materialized⟩ := MaterializeCompleteness.executable (source_expands limited n)
    (by cases limited <;> rfl)
  let execution : StructuredResources.FileCertificate timing (supply limited) [] (file limited n) :=
    { totals := totals
      declared := by cases limited <;> rfl
      parameterPoint := by cases limited <;> rfl
      widthsClosed := rfl
      timingDeclared := by cases limited <;> rfl
      fuel := fuel
      ops := trace limited n
      materialized := materialized
      region := region
      bounds := declarations limited n }
  let physical : ProgramResourceBounds.Certificate (machine limited) (fields limited n)
      (file limited n) :=
    { timing := timing
      supply := supply limited
      factories := []
      budget := ⟨4, n * period limited⟩
      machine := written_machine limited
      factorySpecs := by simp
      budgetSpec := (written_bounds limited n).1
      execution := execution
      accepted := accepted }
  obtain ⟨source⟩ := ScopedOwnership.source_obligations limited n
  exact ⟨⟨physical, source⟩⟩

theorem lower (limited : Bool) (n : Nat) {candidateBody : SysProg}
    (candidate : VerifiedResources.Certificate timing (file limited n).env (supply limited)
      [] 4 candidateBody)
    (same : ProgramResourceBounds.SameInstructions (trace limited n) candidate.ops) :
    4 ≤ candidate.ledger.peak ∧ n * floor limited ≤
      TextResourceAudit.completionNs timing (file limited n).env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have work := ProgramResourceBounds.every_schedule_work_floor (trace limited n) candidate same
    .routing (TextResourceAudit.completionNs timing (file limited n).env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [ServiceWorkTransport.image
    (ClosedOperationEnvironment.images env (file limited n).env _ (trace_closed limited n)),
    routing_work] at work
  have capacity : MachineContract.capacity (supply limited) .routing =
      if limited then 2 else 4 := by cases limited <;> decide +kernel
  rw [capacity] at work
  cases limited <;> simp only [Bool.false_eq_true, ↓reduceIte, floor] at * <;> omega

theorem written_resource_bounds (limited : Bool) (n : Nat) :
    ∃ upper lowerBound : AuthoredResourceSpec.Budget,
      AuthoredResourceSpec.readBudget (fields limited n) = some upper ∧
      DeclaredLowerBounds.readLower (fields limited n) = some lowerBound ∧
      Nonempty (VMResources.Certificate (machine limited) (fields limited n) (file limited n)) ∧
      WholeTraceSSA.check (file limited n).env (trace limited n) = true ∧
      (∀ {candidateBody : SysProg}
        (candidate : VerifiedResources.Certificate timing (file limited n).env
          (supply limited) [] 4 candidateBody),
        ProgramResourceBounds.SameInstructions (trace limited n) candidate.ops →
        lowerBound.qubits ≤ candidate.ledger.peak ∧ lowerBound.runtimeNs ≤
          TextResourceAudit.completionNs timing (file limited n).env candidate.ops) := by
  exact ⟨⟨4, n * period limited⟩, ⟨4, n * floor limited⟩,
    (written_bounds limited n).1, (written_bounds limited n).2,
    certified limited n, actual_ssa limited n, lower limited n⟩

#verify_clean trace_closed
#verify_clean actual_physical
#verify_clean declarations
#verify_clean actual_ssa
#verify_clean certified
#verify_clean lower
#verify_clean written_resource_bounds

end FormalRV.Examples.CompactRouting.FullAdmission
