import FormalRV.Examples.StreamingMaintenance.SourceAgreement
import FormalRV.Examples.StreamingMaintenance.FamilyBounds
import FormalRV.Examples.StreamingMaintenance.FamilySSA

/-! All-count physical resource and SSA theorems for the complete parsed compiler outputs.
Upper bounds use the actual emitted nested schedule. Lower bounds quantify over independently
admitted reordering/retiming candidates and do not assume that schedule is optimal. -/
namespace FormalRV.Examples.StreamingMaintenance.SourceResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SourceTiming LocalBatches FamilyResources SourceExpansion
set_option autoImplicit false

theorem declared_data (v : Variant) (n : Nat) :
    (output v).totals.map (fun totals ↦
      totals.data.eval (Materialize.envOf [(parameter v, n)])) = some 4 := by
  cases v <;> rfl

theorem upper (v : Variant) (n : Nat) :
    ∃ result : VerifiedResources.Certificate (timing v) env (supply v) [] 4
        (Materialize.asProgram (trace v n)),
      result.ops = trace v n ∧ AuthoredResourceSpec.Budget.check
        ⟨5, StreamingDecode.completion n (capacity v) 7700 (latency v)⟩ result = true := by
  obtain ⟨saved, exactOps, bounded⟩ := FamilyResources.every_count v n
  have same : (trace v n).map (EvaluatedTrace.operation env) =
      saved.ops.map (EvaluatedTrace.operation env) := by
    rw [exactOps]
    exact SourceAgreement.every_count v n
  exact ⟨EvaluatedTrace.transport saved (trace v n) same, rfl,
    EvaluatedTrace.transport_budget saved (trace v n) same _ bounded⟩

theorem ssa (v : Variant) (n : Nat) : WholeTraceSSA.check env (trace v n) = true :=
  EvaluatedTrace.transport_ssa (trace v n) (scheduled v n) (SourceAgreement.every_count v n)
    (FamilySSA.every_count v n)

theorem work (v : Variant) (n : Nat) :
    ProgramResourceBounds.work (timing v) env [] .gates (trace v n) = 1700 * n := by
  rw [EvaluatedTrace.work (timing v) env [] .gates (trace v n), SourceAgreement.every_count,
    ← EvaluatedTrace.work, FamilyBounds.work]

theorem lower (v : Variant) (n : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate (timing v) env (supply v) [] 4 body)
    (same : ProgramResourceBounds.SameInstructions (trace v n) candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      1700 * n ≤ TextResourceAudit.completionNs (timing v) env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor (trace v n) candidate same
    .gates (TextResourceAudit.completionNs (timing v) env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [work] at floor
  have gateCapacity : MachineContract.capacity (supply v) .gates = 1 := by
    cases v <;> decide +kernel
  rw [gateCapacity, Nat.one_mul] at floor
  exact ⟨ProgramResourceBounds.data_qubit_floor candidate, floor⟩

/-- The file, scalar witness, machine, both source loops and authored upper budget are linked. -/
theorem upper_from_text (v : Variant) (n : Nat) :
    Materialize.materialize 256 [(parameter v, n)] (output v).gadgets (output v).body =
      some (trace v n) ∧
    (output v).totals.map (fun totals ↦
      totals.data.eval (Materialize.envOf [(parameter v, n)])) = some 4 ∧
    AuthoredResourceSpec.machineBinds (machine v) (output v) (timing v) (supply v) = true ∧
    WholeTraceSSA.check env (trace v n) = true ∧
    ∃ result : VerifiedResources.Certificate (timing v) env (supply v) [] 4
        (Materialize.asProgram (trace v n)),
      result.ops = trace v n ∧ ∃ budget,
        AuthoredResourceSpec.readBudget (FamilyBounds.fields v n) = some budget ∧
          budget.check result = true := by
  obtain ⟨result, exactOps, bound⟩ := upper v n
  have expanded := SourceExpansion.every_count v n
  rw [← (complete_shape v).2.1] at expanded
  exact ⟨expanded, declared_data v n, FamilyBounds.machine_bound v, ssa v n,
    result, exactOps, _, (FamilyBounds.written v n).1, bound⟩

theorem lower_from_text (v : Variant) (n : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate (timing v) env (supply v) [] 4 body)
    (same : ProgramResourceBounds.SameInstructions (trace v n) candidate.ops) :
    ∃ budget, DeclaredLowerBounds.readLower (FamilyBounds.fields v n) = some budget ∧
      budget.qubits ≤ candidate.ledger.peak ∧
      budget.runtimeNs ≤ TextResourceAudit.completionNs (timing v) env candidate.ops :=
  ⟨_, (FamilyBounds.written v n).2, lower v n candidate same⟩

/-- A large parsed-source instance is obtained without expanding or checking its full trace. -/
theorem billion_rounds (v : Variant) :
    Materialize.materialize 256 [(parameter v, 1000000000)] [] (output v).body =
        some (trace v 1000000000) ∧
      ∃ result : VerifiedResources.Certificate (timing v) env (supply v) [] 4
          (Materialize.asProgram (trace v 1000000000)),
        result.ops = trace v 1000000000 ∧ AuthoredResourceSpec.Budget.check
          ⟨5, StreamingDecode.completion 1000000000 (capacity v) 7700 (latency v)⟩ result = true :=
  ⟨SourceExpansion.every_count v 1000000000, upper v 1000000000⟩

#verify_clean declared_data
#verify_clean upper
#verify_clean ssa
#verify_clean work
#verify_clean lower
#verify_clean upper_from_text
#verify_clean lower_from_text
#verify_clean billion_rounds
end FormalRV.Examples.StreamingMaintenance.SourceResources
