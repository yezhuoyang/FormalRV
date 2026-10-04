import FormalRV.Examples.GE2021PreparationShared.EncoderInput
import FormalRV.Examples.GE2021PreparationShared.PreparationMemory
import FormalRV.QParamSpecSys.CallExecution.OwnedReleaseRule
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceAssembly

/-! Close the actual final release through the caller's ownership boundary. It
returns all 729 resident ancillas and keeps the maintenance workspace peak. -/
namespace FormalRV.Examples.GE2021PreparationShared.FinalRelease
open FormalRV.System.SysProg QParamSpecSys Materialize Lifetimes
open CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def program := match EncoderInput.tail with | .seq _ release => release | _ => .skip
def raw := match program with
  | .forRange _ _ _ _ (.op op) => op
  | _ => {kind := .releaseAncilla (.lit 0), qubits := [], startAt := ⟨.lit 0, .ns⟩}
def op := instantiateOp [("rv_release_present", 0)] 0 raw

theorem tail_structure : EncoderInput.tail = .seq PreparationLoop.loop program := rfl
theorem structure_eq : program =
    .forRange "rv_release_present" (.lit 0) (.lit 1) ⟨.lit 0, .ns⟩ (.op raw) := rfl

theorem source (active : List String) : Expands Input.program.gadgets [] [] active 0 program [op] := by
  rw [structure_eq]
  exact .loop (by rfl) (.cons (.op (by rfl)) .nil)

def block (active : List String) : SourceServices.Block Input.timing Input.program.gadgets []
    (PlacementContract.fields []) (VerifiedResources.factoryDemand []) [] active 0 program :=
  PrimitiveSourceAssembly.block (source active) (by rfl)

theorem rule : Rule Input.timing EncoderInput.env (CallMemory.events EncoderInput.env [.primitive op])
    PreparationLoopMemory.resident [] 11396320 11396320 1358 :=
  OwnedReleaseRule.release_all Input.timing EncoderInput.env op (.lit 729)
    PreparationLoopMemory.resident 11396320 1358 (by rfl) (by rfl) (by decide)
    (by rfl) PreparationLoopMemory.resident_count (by decide +kernel)
    (of_decide_eq_true PreparationLoopMemory.resident_unique) (by rfl)

/-- Release cannot reset the previously recorded private-workspace peak. -/
theorem released : ∃ after,
    CallMemory.run Input.timing EncoderInput.env (CallMemory.events EncoderInput.env [.primitive op])
      (PreparationMemory.certificate []).final = some after ∧
    after.outside.live = [] ∧ after.frames = [] ∧ after.peak ≤ 1358 ∧
    (PreparationMemory.certificate []).final.peak ≤ after.peak := by
  obtain ⟨after, ran, ready, _⟩ := rule _ (PreparationMemory.execution []).choose_spec.2.1
    (PreparationMemory.execution []).choose_spec.2.2
  have empty := ready.ports.length_eq
  simp only [List.length_map, List.length_nil, List.length_eq_zero_iff] at empty
  exact ⟨after, ran, empty, ready.closed.frames, ready.closed.peak, CallMemory.run_peak_mono ran⟩

#verify_clean tail_structure
#verify_clean structure_eq
#verify_clean source
#verify_clean block
#verify_clean rule
#verify_clean released
end FormalRV.Examples.GE2021PreparationShared.FinalRelease
