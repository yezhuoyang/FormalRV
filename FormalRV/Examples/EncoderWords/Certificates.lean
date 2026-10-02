import FormalRV.Examples.EncoderWords.Steane
import FormalRV.Examples.EncoderWords.Surface3
import FormalRV.Examples.EncoderWords.Surface5
import FormalRV.Examples.EncoderWords.TwoLogical

/-! The compiler exports each actual encoder word and its declared code. Kernel checking proves
all requested observables, without expanding a statevector. Export/parser refinement and full
scheduled instruction recognition are separate from these local encoder certificates. -/
namespace FormalRV.Examples.EncoderWords

open Matrix FormalRV.Compile SignedEncoderTableau SignedPauliMatrix
open FormalRV.Framework.PauliSem FormalRV.QParamQEC.Syntax

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def wrongPhase {n : Nat} (word : List (Instruction n)) := word.map fun a ↦
  match a.gate with
  | .control .s => {a with gate := .control .sdg}
  | _ => a

theorem phase_mutations_rejected :
    EncoderCodeContract.check Steane.code (wrongPhase Steane.word) = false ∧
    EncoderCodeContract.check Surface3.code (wrongPhase Surface3.word) = false ∧
    EncoderCodeContract.check Surface5.code (wrongPhase Surface5.word) = false ∧
    EncoderCodeContract.check TwoLogical.code (wrongPhase TwoLogical.word) = false := by
  decide +kernel

theorem requested_counts :
    (EncoderCodeContract.requested 5 Steane.code).map List.length = some 7 ∧
    (EncoderCodeContract.requested 7 Surface3.code).map List.length = some 9 ∧
    (EncoderCodeContract.requested 23 Surface5.code).map List.length = some 25 ∧
    (EncoderCodeContract.requested 4 TwoLogical.code).map List.length = some 6 := by
  decide +kernel

/-- A local accepted certificate discharges all code-directed eigenstate obligations together. -/
theorem certificate {n : Nat} (code : CodeBlock) (gs : List (Instruction n))
    (h : EncoderCodeContract.check code gs = true) :
    let v := SystemControlled.chronologicalProduct (gs.map matrix) *ᵥ
      EncoderZeroState.state (n + 2)
    star v ⬝ᵥ v = 1 ∧ ∃ ps : List PauliString,
      EncoderCodeContract.requested n code = some ps ∧
        ∀ p ∈ ps, signedMatrix (n + 2) p *ᵥ v = v := EncoderCodeContract.check_sound code gs h

theorem steane_certificate : EncoderCodeContract.Conclusion Steane.code Steane.word :=
  EncoderCodeContract.check_sound Steane.code Steane.word Steane.accepted
theorem surface3_certificate : EncoderCodeContract.Conclusion Surface3.code Surface3.word :=
  EncoderCodeContract.check_sound Surface3.code Surface3.word Surface3.accepted
theorem surface5_certificate : EncoderCodeContract.Conclusion Surface5.code Surface5.word :=
  EncoderCodeContract.check_sound Surface5.code Surface5.word Surface5.accepted
theorem two_logical_certificate : EncoderCodeContract.Conclusion TwoLogical.code TwoLogical.word :=
  EncoderCodeContract.check_sound TwoLogical.code TwoLogical.word TwoLogical.accepted

#verify_clean phase_mutations_rejected
#verify_clean requested_counts
#verify_clean certificate
#verify_clean steane_certificate
#verify_clean surface3_certificate
#verify_clean surface5_certificate
#verify_clean two_logical_certificate

end FormalRV.Examples.EncoderWords
