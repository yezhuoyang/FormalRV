import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Runway.HoareRunwayValue
import FormalRV.QParamSpec.Basis.Phase.PhaseBandBasis
import FormalRV.Arithmetic.Windowed.WindowedArith
import Mathlib.Data.Nat.Bitwise

/-!
# Physical-window weights of the source and the windowed table values

This module defines the source's physical-window value `sourceWindowN` and connects it to the windowed
multiplication theorem. The top program admits the single-piece binary layout
(`sourceWindow_single_piece`), while the general source expression keeps its piece geometry and its
final-window zero padding (`sourceWindow_on_window`). `window_table_sum_correct` shows that the source
weights supply the modular-window table values.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace FormalRV.Audit.GidneyEkera2021.HoareWindowValue

open Finset
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisPhaseBand
open FormalRV.Audit.GidneyEkera2021.HoareLookupAddContract
open FormalRV.Audit.GidneyEkera2021.HoareRunwayValue
open FormalRV.Shor.WindowedArith

def sourceWindowN (bits gSep pieceLen wMul k y : Nat) : Nat :=
  ∑ i ∈ range wMul, if k * wMul + i < ((bits + gSep - 1) / gSep) * pieceLen then
    bitN y i * 2 ^ ((k * wMul + i) / pieceLen * gSep + (k * wMul + i) % pieceLen) else 0

theorem sourceWindow_single_piece (n w k y : Nat) (hn : 0 < n) :
    sourceWindowN n n n w k y =
      ∑ i ∈ range w, if k * w + i < n then bitN y i * 2 ^ (k * w + i) else 0 := by
  have hc : (n + n - 1) / n = 1 := by apply Nat.div_eq_of_lt_le <;> omega
  have hweight (i : Nat) : (k * w + i) / n * n + (k * w + i) % n = k * w + i := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  unfold sourceWindowN
  simp only [hc, one_mul, hweight]

theorem window_testBit (w y k i : Nat) (hi : i < w) :
    (window w y k).testBit i = y.testBit (k * w + i) := by
  rw [window, ← pow_mul, Nat.testBit_mod_two_pow]
  simp [hi, Nat.testBit_div_two_pow, Nat.mul_comm, Nat.add_comm]

/-- The guard on the last physical window removes only zero padding of a bounded source word. -/
theorem sourceWindow_on_window (n w k y : Nat) (hn : 0 < n) (hy : y < 2 ^ n) :
    sourceWindowN n n n w k (window w y k) = (2 ^ w) ^ k * window w y k := by
  rw [sourceWindow_single_piece n w k _ hn]
  have hz (i : Nat) (hi : i < w) (hout : ¬ k * w + i < n) :
      bitN (window w y k) i = 0 := by
    unfold bitN
    rw [window_testBit w y k i hi,
      Nat.testBit_eq_false_of_lt
        (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ k * w + i)))]
    rfl
  calc
    (∑ i ∈ range w, if k * w + i < n then
        bitN (window w y k) i * 2 ^ (k * w + i) else 0) =
        ∑ i ∈ range w, bitN (window w y k) i * 2 ^ (k * w + i) := by
      apply sum_congr rfl
      intro i hi
      by_cases hb : k * w + i < n
      · rw [if_pos hb]
      · rw [if_neg hb, hz i (mem_range.mp hi) hb, zero_mul]
    _ = 2 ^ (k * w) * (∑ i ∈ range w,
        if (window w y k).testBit i then 2 ^ i else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_add]
      unfold bitN
      cases (window w y k).testBit i <;> simp
    _ = (2 ^ w) ^ k * window w y k := by
      rw [sum_bits_eq, Nat.mod_eq_of_lt (window_lt w y k), Nat.mul_comm k w, pow_mul]

/-- The actual source weights therefore supply the existing modular-window table values. -/
theorem window_table_sum_correct (n w count factor N y : Nat)
    (hn : 0 < n) (hy : y < 2 ^ n) (hfit : n ≤ w * count) :
    (∑ k ∈ range count, (factor * sourceWindowN n n n w k (window w y k)) % N) % N =
      factor * y % N := by
  have h := windowed_modProductAdd w count factor N y
    (by rw [← pow_mul]; exact hy.trans_le (Nat.pow_le_pow_right (by decide) hfit))
  convert h using 2
  apply sum_congr rfl
  intro k _
  rw [sourceWindow_on_window n w k y hn hy]
  simp only [tableValue, Nat.mul_assoc]

#verify_clean sourceWindow_single_piece
#verify_clean window_testBit
#verify_clean sourceWindow_on_window
#verify_clean window_table_sum_correct

end FormalRV.Audit.GidneyEkera2021.HoareWindowValue
