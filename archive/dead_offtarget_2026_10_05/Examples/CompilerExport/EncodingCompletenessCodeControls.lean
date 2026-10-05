import FormalRV.Compile.Code.SparseEncodingCompleteness
import FormalRV.Examples.CompilerExport.EncodingControls

/-! Complete code-space receipts for the actual Steane and LP2 declarations. -/

namespace FormalRV.Examples.CompilerExport.EncodingCompletenessCodeControls

open FormalRV.Compile
open EncodingControls
open scoped Matrix

set_option maxRecDepth 100000

theorem steane_complete_checked : EncodingCompleteness.check steaneEncoder = true := by
  apply SparseEncodingCompleteness.check_sound
  decide +kernel

#verify_clean steane_complete_checked

theorem lp2_complete_checked : EncodingCompleteness.check lp2Encoder = true := by
  apply SparseEncodingCompleteness.check_sound
  decide +kernel

#verify_clean lp2_complete_checked

def steaneComplete : EncodingCompleteness.Certificate CodeInterpretation.steane :=
  ⟨steaneEncoder, steane_complete_checked⟩

def lp2Complete : EncodingCompleteness.Certificate CodeInterpretation.lp2 :=
  ⟨lp2Encoder, lp2_complete_checked⟩

theorem steane_full_codespace (v : Fin (2 ^ CodeInterpretation.steane.n) → ℂ) :
    (∃ logical, steaneEncoder.matrix *ᵥ logical = v) ↔
      EncodingCompleteness.Codespace CodeInterpretation.steane v := steaneComplete.range_iff v

theorem lp2_full_codespace (v : Fin (2 ^ CodeInterpretation.lp2.n) → ℂ) :
    (∃ logical, lp2Encoder.matrix *ᵥ logical = v) ↔
      EncodingCompleteness.Codespace CodeInterpretation.lp2 v := lp2Complete.range_iff v

#verify_clean steane_full_codespace
#verify_clean lp2_full_codespace

end FormalRV.Examples.CompilerExport.EncodingCompletenessCodeControls
