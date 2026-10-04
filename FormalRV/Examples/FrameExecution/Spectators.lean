import FormalRV.Examples.FrameExecution.QuantumControls
import FormalRV.Compile.System.Physical.SystemFrameSpectators

/-! Reuse the conditional harness's one local quantum proof for arbitrary entangled callers.
The result gives four complete matrices and records, not a reduced-state equality. Caller
spectator storage needs its own resource admission; the seven-qubit certificates describe
the local harness only. -/
namespace FormalRV.Examples.FrameExecution.Spectators

open Matrix FormalRV.Compile FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentTransport SignedPauliMatrix
open scoped Kronecker
set_option autoImplicit false

variable {S : Type*} [Fintype S] [DecidableEq S]
abbrev Caller := SystemFrameSpectators.Density (S := S) 7

noncomputable def project (wire : Nat) (bit : Bool) (state : State (Caller (S := S))) :=
  let projector := FormalRV.PauliRotation.projHalf
    ((1 : Matrix S S ℂ) ⊗ₖ FormalRV.PauliRotation.axisMat 7 [⟨wire, .z⟩]) bit
  measuredState state .c wire bit (projector * state.quantum * projector)

theorem project_block (wire : Nat) (bit : Bool) (state : State (Caller (S := S))) (a b : S) :
    stateMap (fun ρ ↦ SystemChannelFrame.block ρ a b) (project wire bit state) =
      QuantumControls.project wire bit
        (stateMap (fun ρ ↦ SystemChannelFrame.block ρ a b) state) := by
  dsimp only [project, QuantumControls.project, stateMap, measuredState, State.write]
  congr 1
  rw [SystemInstrumentBlock.projector, SystemInstrumentBlock.sandwich]
  rfl

noncomputable def update (n : Fin 3) (state : State (Caller (S := S))) :=
  if SystemSelectors.observed state.records (QuantumControls.groups n) then
    let operator := (1 : Matrix S S ℂ) ⊗ₖ signedMatrix 7 steane_x.receipt.expected
    {state with quantum := operator * state.quantum * operator.conjTranspose}
  else state

theorem update_block (n : Fin 3) (state : State (Caller (S := S))) (a b : S) :
    stateMap (fun ρ ↦ SystemChannelFrame.block ρ a b) (update n state) =
      QuantumControls.update n (stateMap (fun ρ ↦ SystemChannelFrame.block ρ a b) state) := by
  dsimp only [update, QuantumControls.update, stateMap]
  split
  · dsimp only [DirectFrame.action]
    rw [SystemChannelFrame.conjugation]
    rfl
  · rfl

noncomputable def branch (n : Fin 3) (b0 b1 : Bool) (state : State (Caller (S := S))) :=
  update n (project 1 b1 (project 0 b0 state))

theorem branch_block (n : Fin 3) (b0 b1 : Bool) (state : State (Caller (S := S))) (a b : S) :
    stateMap (fun ρ ↦ SystemChannelFrame.block ρ a b) (branch n b0 b1 state) =
      QuantumControls.branch n b0 b1
        (stateMap (fun ρ ↦ SystemChannelFrame.block ρ a b) state) := by
  simp only [branch, QuantumControls.branch, update_block, project_block]

noncomputable def backend : Leaf (Caller (S := S)) :=
  SystemFrameSpectators.leaf 7 0
    (SystemFramedInstrument.leaf (⟨.data, 0⟩ : SystemEncoder.Block 5))

/-- The local receipt is reused once. The caller quantum state need not factor as a tensor. -/
theorem full_execution [Nonempty S] (faster : Bool) (n : Fin 3)
    (state : State (Caller (S := S))) :
    execute backend [] [] 0 (QuantumControls.env n) 0 (QuantumControls.target faster) state =
      .ok [branch n false false state, branch n false true state,
        branch n true false state, branch n true true state] := by
  apply SystemFrameSpectators.summary 7 0 _ steane_x.fallback
    (SystemFramedInstrument.leaf_block (⟨.data, 0⟩ : SystemEncoder.Block 5)) [] [] 0
    (QuantumControls.env n) 0 (QuantumControls.target faster)
    (fun state ↦ [QuantumControls.branch n false false state,
      QuantumControls.branch n false true state, QuantumControls.branch n true false state,
      QuantumControls.branch n true true state])
    (fun state ↦ [branch n false false state, branch n false true state,
      branch n true false state, branch n true true state])
    (QuantumControls.full_execution faster n) ?_ state
  intro state a b
  simp only [resultMap, List.map_cons, List.map_nil, branch_block]

#verify_clean project_block
#verify_clean update_block
#verify_clean branch_block
#verify_clean full_execution

end FormalRV.Examples.FrameExecution.Spectators
