import FormalRV.Compile.Preparation.CanonicalDelivery
import FormalRV.Examples.CompilerExport.EncodingCompletenessControls
import FormalRV.Examples.CompilerExport.EncodingControls

/-! Concrete emitted-band addressing, refusal, and code-derived normalization controls. -/

namespace FormalRV.Examples.CompilerExport.CanonicalDeliveryControls

open FormalRV.Compile
open CanonicalDelivery PreparationExecution
open EncodingCompletenessControls EncodingControls
open scoped Matrix BigOperators

def middleT : Certificate surface1 3 1 .tState (0, 1) := ⟨by decide +kernel⟩
def upperY : Certificate surface1 3 0 .yState (2, 3) := ⟨by decide +kernel⟩
def tripleCCZ : Certificate surface1 5 1 .cczState (0, 3) := ⟨by decide +kernel⟩

theorem middle_t_bit :
    ((middleT.carrier surface1Encoder).partition (2 : Fin 8)).2.val = 1 := by decide +kernel

theorem middle_t_spectator :
    ((middleT.carrier surface1Encoder).partition (5 : Fin 8)).2.val = 0 := by decide +kernel

theorem upper_y_bit :
    ((upperY.carrier surface1Encoder).partition (4 : Fin 8)).2.val = 1 := by decide +kernel

theorem ccz_three_bits :
    ((tripleCCZ.carrier surface1Encoder).partition (14 : Fin 32)).2.val = 7 := by decide +kernel

theorem ccz_lower_spectator :
    ((tripleCCZ.carrier surface1Encoder).partition (1 : Fin 32)).2.val = 0 := by decide +kernel

theorem wrong_t_band_refused : check surface1 3 0 .tState (0, 2) = false := by decide +kernel

theorem ccz_single_block_refused : check surface1 3 0 .cczState (0, 1) = false := by decide +kernel

theorem ccz_out_of_bounds_refused : check surface1 3 1 .cczState (0, 3) = false := by decide +kernel

theorem empty_logical_code_refused : check bell 6 0 .tState (0, 1) = false := by decide +kernel

def steaneT : Certificate CodeInterpretation.steane 9 1 .tState (0, 1) :=
  ⟨by decide +kernel⟩

def lp2CCZ : Certificate CodeInterpretation.lp2 20 1 .cczState (0, 3) :=
  ⟨by decide +kernel⟩

theorem steane_t_normalized :
    ∑ i, (steaneT.carrier steaneEncoder).prepared i *
      star ((steaneT.carrier steaneEncoder).prepared i) = 1 :=
  steaneT.normalized steaneEncoder

theorem lp2_ccz_normalized :
    ∑ i, (lp2CCZ.carrier lp2Encoder).prepared i *
      star ((lp2CCZ.carrier lp2Encoder).prepared i) = 1 :=
  lp2CCZ.normalized lp2Encoder

/-- The CCZ carrier has eighteen physical bits, across three six-qubit blocks. -/
theorem lp2_ccz_last_physical_wire :
    place 1 CodeInterpretation.lp2.n (0 + 2) 5 = 18 ∧
      place 1 CodeInterpretation.lp2.n (0 + 2) 5 < 20 := by
  constructor
  · decide +kernel
  · exact (lp2CCZ.band_address 2 (by decide) 5 (by decide)).2

theorem middle_t_trace (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    Matrix.trace ((middleT.carrier surface1Encoder).targetChannel ρ) = Matrix.trace ρ :=
  middleT.trace surface1Encoder ρ

#verify_clean middle_t_bit
#verify_clean middle_t_spectator
#verify_clean upper_y_bit
#verify_clean ccz_three_bits
#verify_clean ccz_lower_spectator
#verify_clean wrong_t_band_refused
#verify_clean ccz_single_block_refused
#verify_clean ccz_out_of_bounds_refused
#verify_clean empty_logical_code_refused
#verify_clean steane_t_normalized
#verify_clean lp2_ccz_normalized
#verify_clean lp2_ccz_last_physical_wire
#verify_clean middle_t_trace

end FormalRV.Examples.CompilerExport.CanonicalDeliveryControls

