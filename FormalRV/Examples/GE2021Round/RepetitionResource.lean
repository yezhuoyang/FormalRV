import FormalRV.Examples.GE2021Round.RepetitionServices
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport

/-! A complete physical resource certificate for every positive number of real extraction
rounds followed by one sized decoder. The construction composes saved local proofs. Source
call/loop binding and global SSA remain separate from this physical admission interface. -/
namespace FormalRV.Examples.GE2021Round.RepetitionResource
open FormalRV.System.SysProg QParamSpecSys Resource RepetitionServices
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem certified (n : Nat) (positive : 0 < n) :
    ∃ result : VerifiedResources.Certificate timing program.env supply [] 729
        (Materialize.asProgram (operations n)),
      result.ops = operations n ∧ result.ledger.peak ≤ 1358 ∧
      AuthoredResourceSpec.Budget.check ⟨1358, finish n⟩ result = true := by
  obtain ⟨execution, closed, complete⟩ :=
    RepetitionClosed.execution n (inputNs n) positive (input_positive positive)
  let result := ExecutionComposition.verified execution (static n positive).1
    (static n positive).2.1 closed complete (admitted n positive)
  refine ⟨result, rfl, execution.peakBound, ?_⟩
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨execution.peakBound, List.all_eq_true.mpr ?_⟩
  intro window member
  exact decide_eq_true ((TextResourceAudit.completion_le_iff _ _ _ _).mp (completion n)
    window member)

theorem local_routing_work :
    ProgramResourceBounds.work timing program.env [] .routing LeafInput.leafOps = 4212000 := by
  decide +kernel

theorem routing_work (n : Nat) :
    ProgramResourceBounds.work timing program.env [] .routing (operations n) = 4212000 * n := by
  rw [operations, RepetitionClosed.operations, ServiceWorkTransport.append]
  have repeated : ProgramResourceBounds.work timing program.env [] .routing
      (Repetition.operations n) = 4212000 * n := by
    apply ServiceWorkTransport.iterations
    intro i _
    rw [ServiceWorkTransport.shift]
    unfold Repetition.body
    rw [ServiceWorkTransport.image
      (RegisterOffset.images program.env (Repetition.quantum i) (Repetition.classical i)
        LeafInput.leafOps)]
    exact local_routing_work
  rw [repeated]
  simp [ProgramResourceBounds.work, MachineContract.weight, RepetitionDecode.decoder,
    VerifiedResources.factoryDemand]

theorem lower_every_machine (n : Nat) {p : SysProg} {machine : MachineContract.Supply}
    (candidate : VerifiedResources.Certificate timing program.env machine [] 729 p)
    (same : ProgramResourceBounds.SameInstructions (operations n) candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      4212000 * n ≤ machine.routedQubitsPerUs *
        TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor (operations n) candidate same
    .routing _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [routing_work] at bound
  exact bound

theorem lower (n : Nat) {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 729 p)
    (same : ProgramResourceBounds.SameInstructions (operations n) candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      351000 * n ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  obtain ⟨qubits, time⟩ := lower_every_machine n candidate same
  refine ⟨qubits, ?_⟩
  change 4212000 * n ≤ 12 * TextResourceAudit.completionNs timing program.env candidate.ops at time
  omega

theorem realized (n : Nat) (positive : 0 < n) :
    ∃ result : VerifiedResources.Certificate timing program.env supply [] 729
        (Materialize.asProgram (operations n)),
      ProgramResourceBounds.SameInstructions (operations n) result.ops := by
  obtain ⟨result, exactOps, _, _⟩ := certified n positive
  refine ⟨result, ?_⟩
  rw [exactOps]
  exact List.Perm.refl _

theorem twenty_seven : finish 27 = 9666975 ∧ 351000 * 27 = 9477000 := by decide +kernel

#verify_clean certified
#verify_clean local_routing_work
#verify_clean routing_work
#verify_clean lower_every_machine
#verify_clean lower
#verify_clean realized
#verify_clean twenty_seven
end FormalRV.Examples.GE2021Round.RepetitionResource
