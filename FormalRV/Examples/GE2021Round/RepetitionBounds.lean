import FormalRV.Examples.GE2021Round.RepetitionInput
import FormalRV.Examples.GE2021Round.RepetitionResource

/-! Connect the authored parametric bounds to the admitted physical instruction family.
The source header and extraction implementation are bound separately in RepetitionInput;
a full scheduled source certificate still needs the caller expansion, ownership and SSA link. -/
namespace FormalRV.Examples.GE2021Round.RepetitionBounds
open FormalRV.System.SysProg QParamSpecSys Resource RepetitionServices
set_option autoImplicit false

theorem written_budget (n : Nat) :
    AuthoredResourceSpec.readBudget (RepetitionInput.fields n) = some ⟨1358, finish n⟩ := by
  have raw : AuthoredResourceSpec.readBudget (RepetitionInput.fields n) =
      some ⟨1358, 353800 * n + (728000 * n + 191) / 192 + 12000⟩ := by rfl
  have amount : 728 * n * 1000 + 192 - 1 = 728000 * n + 191 := by omega
  simpa only [finish, inputNs, DecoderInputTime.transfer, amount] using raw

theorem authored_upper (n : Nat) (positive : 0 < n) :
    ∃ result : VerifiedResources.Certificate timing program.env supply [] 729
        (Materialize.asProgram (operations n)),
      ∃ budget, AuthoredResourceSpec.readBudget (RepetitionInput.fields n) = some budget ∧
        result.ops = operations n ∧ AuthoredResourceSpec.Budget.check budget result = true := by
  obtain ⟨result, exactOps, _, checked⟩ := RepetitionResource.certified n positive
  exact ⟨result, ⟨1358, finish n⟩, written_budget n, exactOps, checked⟩

theorem twenty_seven_bounds :
    AuthoredResourceSpec.readBudget (RepetitionInput.fields 27) = some ⟨1358, 9666975⟩ ∧
    AuthoredResourceSpec.required (RepetitionInput.fields 27) "runtime_ns_min" = some 9477000 := by
  constructor
  · rw [written_budget]
    rfl
  · exact (RepetitionInput.written_bounds 27).2.2.2

#verify_clean written_budget
#verify_clean authored_upper
#verify_clean twenty_seven_bounds
end FormalRV.Examples.GE2021Round.RepetitionBounds
