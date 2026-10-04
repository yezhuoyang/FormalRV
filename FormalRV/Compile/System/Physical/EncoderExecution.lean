import FormalRV.Compile.System.Physical.EncoderSingleRefinement
import FormalRV.Compile.System.Physical.EncoderCodeContract

/-! The checked tableau word refines the existing addressed circuit operators. This adapter
keeps chronological order and exact complex phase, and transports the whole code contract.
It does not replace protocol, timing, ownership or source-to-instruction validation. -/
namespace FormalRV.Compile.EncoderExecution

open Matrix FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open SignedEncoderTableau SignedEncoderPrimitives
open FormalRV.QParamQEC.Syntax SignedPauliMatrix

noncomputable def operator {n : Nat} (a : Instruction n) :=
  match a.gate with
  | .control g => pad_u (n + 2) (n + 2 - a.control.val - 1) (gate g)
  | .target g => pad_u (n + 2) (n + 2 - a.target.val - 1) (gate g)
  | .cnot => applyMat (n + 2) (.CX a.control.val a.target.val)

theorem primitive {n : Nat} (a : Instruction n) : matrix a = operator a := by
  rcases a with ⟨c, t, h, g⟩
  cases g with
  | control g => exact EncoderSingleRefinement.control_addressed c t h g
  | target g => exact EncoderSingleRefinement.target_addressed c t h g
  | cnot => exact EncoderPrimitiveRefinement.cnot_addressed c t h

theorem word {n : Nat} (gs : List (Instruction n)) :
    SystemControlled.chronologicalProduct (gs.map matrix) =
      SystemControlled.chronologicalProduct (gs.map operator) := by
  congr 1
  exact List.map_congr_left fun a _ ↦ primitive a

def Conclusion {n : Nat} (code : CodeBlock) (gs : List (Instruction n)) : Prop :=
  let v := SystemControlled.chronologicalProduct (gs.map operator) *ᵥ
    EncoderZeroState.state (n + 2)
  star v ⬝ᵥ v = 1 ∧ ∃ ps, EncoderCodeContract.requested n code = some ps ∧
    ∀ p ∈ ps, signedMatrix (n + 2) p *ᵥ v = v

theorem check_sound {n : Nat} (code : CodeBlock) (gs : List (Instruction n))
    (h : EncoderCodeContract.check code gs = true) : Conclusion code gs := by
  have hc := EncoderCodeContract.check_sound code gs h
  unfold EncoderCodeContract.Conclusion at hc
  rwa [word] at hc

#verify_clean primitive
#verify_clean word
#verify_clean check_sound

end FormalRV.Compile.EncoderExecution
