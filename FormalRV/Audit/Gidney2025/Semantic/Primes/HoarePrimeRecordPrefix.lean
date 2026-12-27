import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeStepAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Locality.HoareUnloop3RecordSource

/-!
# Scalar admission for the prime record prefix

This module gives the shared scalar admission for the prime record prefix: `fourth_prefix_le_width` shows
that the first four calls' record allocations fit the complete prime allocation. It depends on the parsed
allocation and its arithmetic, independently of the third-loop implementation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoarePrimeRecordPrefix

open HoarePrimeRecordWidth (widthInt)
open HoarePrimeStepAdmission (recordWidth)
open HoareUnloop3RecordSource (forwardBase loopWidth initialWidth outerWidth stepWidth)

/-- The first four calls' record allocations fit the complete prime allocation. -/
theorem fourth_prefix_le_width (v : String → Nat)
    (hD : 2 ≤ v "D") (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") :
    forwardBase v + loopWidth v + HoareUnloop3RecordSource.fourthWidth v ≤
      v "cb" + recordWidth v := by
  have pow_gap (n : Nat) : (0 : Int) ≤ 2 ^ n - n - 1 := by
    have h : (n : Int) + 1 ≤ 2 ^ n := by
      exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
    omega
  have hp3s := pow_gap (v "w3")
  have h3 : (0 : Int) ≤ 2 ^ (2 * v "w3") - 2 * v "w3" - 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using! pow_gap (2 * v "w3")
  have hwa : (0 : Int) ≤ v "W3a" - (2 : Int) := by omega
  have hdc : (0 : Int) ≤ v "D" - (v "cl" : Int) := by omega
  have hsum : (0 : Int) ≤ v "D" + v "cl" - 2 := by omega
  have htail : (0 : Int) ≤
      ((v "W3a" - (2 : Int)) * (2 * v "W3b" *
        (2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1) + 5 * v "ell" + 5 +
          2 * (2 ^ v "w3" - v "w3" - 1))) +
        2 * v "ell" + 2 + 2 * (2 ^ v "w3" - v "w3" - 1)) +
      (v "D" - (v "cl" : Int)) * (v "D" + v "cl" - 2) := by positivity
  have h4n : v "w4" ≤ 2 * (2 ^ v "w4" - v "w4") + 5 * v "f" +
      2 ^ (v "w4" / 2) + 2 ^ (v "w4" - v "w4" / 2) := by
    have hh := Nat.le_of_lt (Nat.lt_two_pow_self (n := v "w4" / 2))
    have hl := Nat.le_of_lt (Nat.lt_two_pow_self (n := v "w4" - v "w4" / 2))
    have hs := Nat.sub_add_cancel (Nat.div_le_self (v "w4") 2)
    omega
  have hp4 := Nat.le_of_lt (Nat.lt_two_pow_self (n := v "w4"))
  have hw : (recordWidth v : Int) = widthInt v :=
    Int.toNat_of_nonneg (HoarePrimeRecordWidth.widthInt_nonneg v hD hcl ha)
  have hp1 : v "w1" ≤ 2 ^ v "w1" := Nat.le_of_lt Nat.lt_two_pow_self
  have hp3 : 2 * v "w3" ≤ 2 ^ (2 * v "w3") := Nat.le_of_lt Nat.lt_two_pow_self
  have hi3 : 1 ≤ 2 ^ (2 * v "w3") - 2 * v "w3" := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3"); omega
  have hi1 : 2 ≤ 2 ^ v "w1" - v "w1" + 2 * v "D" := by omega
  have hid : 2 ≤ v "D" + v "cl" := by omega
  suffices h : ((forwardBase v + loopWidth v +
      HoareUnloop3RecordSource.fourthWidth v : Nat) : Int) ≤
      ((v "cb" + recordWidth v : Nat) : Int) by exact_mod_cast h
  simp only [HoareUnloop3RecordSource.fourthWidth, Nat.cast_sub h4n,
    forwardBase, loopWidth, initialWidth, outerWidth, stepWidth,
    Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub hp3, Nat.cast_sub hp4,
    Nat.cast_sub hi3, Nat.cast_sub hi1, Nat.cast_sub hid, Nat.cast_sub hcl,
    Nat.cast_sub ha, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hw, widthInt]
  linarith only [htail]

#verify_clean fourth_prefix_le_width

end FormalRV.Audit.Gidney2025.HoarePrimeRecordPrefix
