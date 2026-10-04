import FormalRV.Examples.GE2021Round.RepetitionDecode
import FormalRV.QParamSpecSys.Execution.PassiveExecution

/-! The batch decoder closes the saved loop execution while preserving its released workspace
and qubit peak. The complete physical resource theorem additionally supplies service admission. -/
namespace FormalRV.Examples.GE2021Round.RepetitionClosed
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Resource RepetitionDecode
set_option autoImplicit false

def operations (n inputNs : Nat) := Repetition.operations n ++ [decoder n inputNs]

theorem execution (n inputNs : Nat) (positive : 0 < n) (inputPositive : 0 < inputNs) :
    ∃ result : ExecutionComposition.Certificate timing program.env (operations n inputNs)
        (Lifetimes.initial LeafExecution.inputs) (Protocol.initial []) 1358,
      VerifiedResources.closed result.memoryAfter = true ∧
      Protocol.complete result.protocolAfter = true := by
  obtain ⟨prior, ready, records⟩ := Repetition.all_counts n
  obtain ⟨after, ran, complete, _⟩ := RepetitionDecode.all_counts n inputNs positive inputPositive
  have memory := PassiveExecution.step (timing := timing) (env := program.env)
    (Lifetimes.run_live_le_peak (Lifetimes.initial_live_le_peak _) prior.lifetime)
    (op := decoder n inputNs) ⟨rfl, rfl, rfl, rfl⟩ (by rfl)
    (by change 0 < 12000 + inputNs; omega) ready.memoryClock
  refine ⟨⟨{prior.memoryAfter with lastStart := 353800 * n}, after, ?_, ran,
    prior.peakBound⟩, ?_, complete⟩
  · rw [operations, Lifetimes.run_append, prior.lifetime, Option.bind_some]
    simp only [Lifetimes.run, memory, Option.bind_some]
    rfl
  · apply List.all_eq_true.mpr
    intro lease member
    have present : lease.key ∈ LeafExecution.inputs := by
      rw [← ready.keys]
      exact List.mem_map.mpr ⟨lease, member, rfl⟩
    obtain ⟨index, _, equal⟩ := List.mem_map.mp present
    change (lease.key.1 == Reg.data) = true
    rw [← equal]
    rfl

#verify_clean execution
end FormalRV.Examples.GE2021Round.RepetitionClosed
