import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRStyle
import FormalRV.Arithmetic.Cuccaro.CuccaroAddConst

/-!
# Skeleton of the SQIR-style modular add-constant gate

This module adapts SQIR's register-to-register `modadder21` (`ModMult.v`) to a register-to-constant
modular addition `target ← (target + c) mod N` and defines its first two stages as
`sqir_style_modAddConst_skeleton`: `cuccaro_addConstGate c` followed by the comparator
`sqir_style_compareConst_candidate N`, which writes `decide (N ≤ target)` to an external flag; the
conditional subtraction and flag uncompute are not part of this module. It proves well-typedness and
the bit-level and decoded behavior of the skeleton, packaged in
`sqir_style_modAddConst_skeleton_clean`: target `(x + c) % 2^bits`, read register 0 and carry-in
restored.

## The SQIR sequence and its adaptation

SQIR's `modadder21` (`ModMult.v`, lines 134-137) computes `[M][x][y] → [M][(x+y) % M][y]` as
`swapper02; adder01; swapper02` (target gets `(target + y) mod 2^n`), `comparator01` (flag gets
`decide (M ≤ target)`), `bygatectrl 1 subtractor01; bcx 1` (conditional subtraction of `M`, flag
flip), then `swapper02; bcinv comparator01; swapper02` to uncompute the flag. Shor's multiplier
multiplies by a classical constant, so the adapted sequence is `cuccaro_addConstGate c`, then
`sqir_style_compareConst_candidate N`, then a conditional subtraction of `N`, then the flag
uncompute. The conditional subtraction needs a controlled `CCX`, which the `Gate` IR lacks, so it
is built by masked constant preparation in `CuccaroSQIRCondAdd`.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-! ## Skeleton definition. -/

/-- **Skeleton modular add-constant** (Tick 53).  Composes the clean
add-const + clean compare-const primitives.  The result has the target
register holding `(x + c) mod 2^bits` and the external flag at `flagPos`
holding `decide (N ≤ x + c)`. -/
def sqir_style_modAddConst_skeleton
    (bits q_start N c flagPos : Nat) : Gate :=
  seq (cuccaro_addConstGate bits q_start c)
      (sqir_style_compareConst_candidate bits q_start N flagPos)

/-! ## WellTyped. -/

theorem sqir_style_modAddConst_skeleton_wellTyped
    (bits q_start N c flagPos dim : Nat)
    (h_workspace : q_start + 2 * bits + 1 ≤ dim)
    (h_flag : flagPos < dim)
    (h_flag_distinct : flagPos ≠ q_start + 2 * bits) :
    Gate.WellTyped dim
        (sqir_style_modAddConst_skeleton bits q_start N c flagPos) := by
  refine ⟨?_, ?_⟩
  · exact cuccaro_addConstGate_wellTyped bits q_start c dim h_workspace
  · exact sqir_style_compareConst_candidate_wellTyped bits q_start N flagPos dim
      h_workspace h_flag h_flag_distinct

/-! ## Workspace bit-level theorems for the skeleton.

These bit-level theorems characterize what the skeleton does WITHOUT
the full flag theorem (which is deferred). The skeleton is the
composition addConst + compare; per Tick 51-52's results, each
component cleanly restores its workspace AND the compare doesn't
touch the target. So the skeleton's overall effect on the workspace
is precisely the addConst's effect. -/

/-- **Target bit after the skeleton.**  At each target position
`q_start + 2*i + 1` for `i < bits`, the output equals `(x+c).testBit i`. -/
theorem sqir_style_modAddConst_skeleton_target_bit
    (bits q_start N c x flagPos : Nat)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hc : c < 2^bits) (hx : x < 2^bits)
    (h_flag_above : q_start + 2 * bits + 1 ≤ flagPos) :
    ∀ i, i < bits →
      Gate.applyNat (sqir_style_modAddConst_skeleton bits q_start N c flagPos)
        (cuccaro_input_F q_start false 0 x) (q_start + 2 * i + 1)
      = (x + c).testBit i := by
  intro i hi
  show Gate.applyNat
      (seq (cuccaro_addConstGate bits q_start c)
            (sqir_style_compareConst_candidate bits q_start N flagPos))
      (cuccaro_input_F q_start false 0 x) (q_start + 2 * i + 1) = _
  simp only [Gate.applyNat_seq]
  -- compareConst restores the target position (workspace restoration).
  rw [sqir_style_compareConst_candidate_workspace_restored_at bits q_start N
        flagPos _ h_flag_above (q_start + 2 * i + 1) (by omega) (by omega)]
  -- And addConst writes (x+c).testBit i to target position.
  exact cuccaro_addConstGate_target_bit bits q_start c x i hi hc

/-- **Read bit after the skeleton.**  At each read position
`q_start + 2*i + 2` for `i < bits`, the output equals `false`. -/
theorem sqir_style_modAddConst_skeleton_read_bit
    (bits q_start N c x flagPos : Nat)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hc : c < 2^bits) (hx : x < 2^bits)
    (h_flag_above : q_start + 2 * bits + 1 ≤ flagPos) :
    ∀ i, i < bits →
      Gate.applyNat (sqir_style_modAddConst_skeleton bits q_start N c flagPos)
        (cuccaro_input_F q_start false 0 x) (q_start + 2 * i + 2)
      = false := by
  intro i hi
  show Gate.applyNat
      (seq (cuccaro_addConstGate bits q_start c)
            (sqir_style_compareConst_candidate bits q_start N flagPos))
      (cuccaro_input_F q_start false 0 x) (q_start + 2 * i + 2) = _
  simp only [Gate.applyNat_seq]
  rw [sqir_style_compareConst_candidate_workspace_restored_at bits q_start N
        flagPos _ h_flag_above (q_start + 2 * i + 2) (by omega) (by omega)]
  exact cuccaro_addConstGate_read_bit bits q_start c x i hi

/-- **Carry-in qubit after the skeleton.**  At position `q_start`, the
output equals `false`. -/
theorem sqir_style_modAddConst_skeleton_carry_in_bit
    (bits q_start N c x flagPos : Nat)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hc : c < 2^bits) (hx : x < 2^bits)
    (h_flag_above : q_start + 2 * bits + 1 ≤ flagPos) :
    Gate.applyNat (sqir_style_modAddConst_skeleton bits q_start N c flagPos)
        (cuccaro_input_F q_start false 0 x) q_start = false := by
  show Gate.applyNat
      (seq (cuccaro_addConstGate bits q_start c)
            (sqir_style_compareConst_candidate bits q_start N flagPos))
      (cuccaro_input_F q_start false 0 x) q_start = _
  simp only [Gate.applyNat_seq]
  rw [sqir_style_compareConst_candidate_workspace_restored_at bits q_start N
        flagPos _ h_flag_above q_start (by omega) (by omega)]
  exact cuccaro_addConstGate_carry_in_bit bits q_start c x

/-! ## Decoded target correctness. -/

/-- **HEADLINE — decoded target correctness.**  After the skeleton, the
target register decodes to `(x + c) % 2^bits`. -/
theorem sqir_style_modAddConst_skeleton_target_decode
    (bits q_start N c x flagPos : Nat)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hc : c < 2^bits) (hx : x < 2^bits)
    (h_flag_above : q_start + 2 * bits + 1 ≤ flagPos) :
    cuccaro_target_val bits q_start
        (Gate.applyNat (sqir_style_modAddConst_skeleton bits q_start N c flagPos)
          (cuccaro_input_F q_start false 0 x))
      = (x + c) % 2^bits := by
  apply cuccaro_target_val_eq_sum_when_bits_match bits q_start (x + c) _
  intro i hi
  exact sqir_style_modAddConst_skeleton_target_bit bits q_start N c x flagPos
    hN_pos hN hc hx h_flag_above i hi

/-- **Decoded read restoration.** -/
theorem sqir_style_modAddConst_skeleton_read_decode
    (bits q_start N c x flagPos : Nat)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hc : c < 2^bits) (hx : x < 2^bits)
    (h_flag_above : q_start + 2 * bits + 1 ≤ flagPos) :
    cuccaro_read_val bits q_start
        (Gate.applyNat (sqir_style_modAddConst_skeleton bits q_start N c flagPos)
          (cuccaro_input_F q_start false 0 x))
      = 0 := by
  have h_eq : cuccaro_read_val bits q_start
        (Gate.applyNat (sqir_style_modAddConst_skeleton bits q_start N c flagPos)
          (cuccaro_input_F q_start false 0 x))
      = 0 % 2^bits := by
    apply cuccaro_read_val_eq_sum_when_bits_match bits q_start 0 _
    intro i hi
    rw [sqir_style_modAddConst_skeleton_read_bit bits q_start N c x flagPos
          hN_pos hN hc hx h_flag_above i hi]
    simp [Nat.zero_testBit]
  rw [h_eq]
  simp

/-! ## Packaged skeleton primitive. -/

/-- **HEADLINE — packaged skeleton primitive.**  Bundles WellTyped +
target decode + read restored + carry-in restored.  The flag-behavior
theorem is DEFERRED to Tick 54 (requires the input-state equivalence
argument and is needed for the controlled-sub-N step). -/
theorem sqir_style_modAddConst_skeleton_clean
    (bits q_start N c x flagPos dim : Nat)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hc : c < 2^bits) (hx : x < 2^bits)
    (h_workspace : q_start + 2 * bits + 1 ≤ dim)
    (h_flag : flagPos < dim)
    (h_flag_distinct : flagPos ≠ q_start + 2 * bits)
    (h_flag_above : q_start + 2 * bits + 1 ≤ flagPos) :
    Gate.WellTyped dim
        (sqir_style_modAddConst_skeleton bits q_start N c flagPos)
    ∧ cuccaro_target_val bits q_start
          (Gate.applyNat (sqir_style_modAddConst_skeleton bits q_start N c flagPos)
            (cuccaro_input_F q_start false 0 x))
        = (x + c) % 2^bits
    ∧ cuccaro_read_val bits q_start
          (Gate.applyNat (sqir_style_modAddConst_skeleton bits q_start N c flagPos)
            (cuccaro_input_F q_start false 0 x))
        = 0
    ∧ Gate.applyNat (sqir_style_modAddConst_skeleton bits q_start N c flagPos)
          (cuccaro_input_F q_start false 0 x) q_start = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sqir_style_modAddConst_skeleton_wellTyped bits q_start N c flagPos dim
      h_workspace h_flag h_flag_distinct
  · exact sqir_style_modAddConst_skeleton_target_decode bits q_start N c x flagPos
      hN_pos hN hc hx h_flag_above
  · exact sqir_style_modAddConst_skeleton_read_decode bits q_start N c x flagPos
      hN_pos hN hc hx h_flag_above
  · exact sqir_style_modAddConst_skeleton_carry_in_bit bits q_start N c x flagPos
      hN_pos hN hc hx h_flag_above

end FormalRV.Arithmetic
