import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLayout
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeRecordWidth

/-!
# The framed `gOnePrime` row as parsed

This module parses the framed `gOnePrime` row as `oprow` and starts reading its `requires` as numbers: the
unit's layout (`OPGeo`) and the scalar facts its calls use. `pW_int` shows that the unit's record width is
the source's width.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAtN)
open HoarePrimeRecordWidth (widthInt width_app_value widthInt_nonneg)

qparmspec_def oprow from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gOnePrime"

/-- the unit's record width is the source's width -/
theorem pW_int (v : String → Nat) (hD : 2 ≤ v "D") (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") :
    (pW v : Int) = widthInt v := by
  have h1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have h3 : 2 * v "w3" < 2 ^ (2 * v "w3") := Nat.lt_two_pow_self
  have h3s : v "w3" < 2 ^ v "w3" := Nat.lt_two_pow_self
  have h4 : v "w4" < 2 ^ v "w4" := Nat.lt_two_pow_self
  have h4l : v "w4" / 2 < 2 ^ (v "w4" / 2) := Nat.lt_two_pow_self
  have h4h : v "w4" - v "w4" / 2 < 2 ^ (v "w4" - v "w4" / 2) := Nat.lt_two_pow_self
  unfold pW l2W HoareLoop3Coherent.spanN HoareUnloop3RecordSource.fourthWidth u3W widthInt
  unfold HoareLoop1LookupContract.recordStride
  push_cast [Nat.cast_sub (show v "w1" ≤ 2 ^ v "w1" by omega),
    Nat.cast_sub (show 2 ≤ 2 ^ v "w1" - v "w1" + 2 * v "D" by omega),
    Nat.cast_sub hcl, Nat.cast_sub (show 2 ≤ v "D" + v "cl" by omega),
    Nat.cast_sub (show 2 * v "w3" ≤ 2 ^ (2 * v "w3") by omega),
    Nat.cast_sub (show 1 ≤ 2 ^ (2 * v "w3") - 2 * v "w3" by omega), Nat.cast_sub ha,
    Nat.cast_sub (show v "w4" ≤ 2 ^ v "w4" by omega),
    Nat.cast_sub (show v "w4" ≤ 2 * (2 ^ v "w4" - v "w4") + 5 * v "f" + 2 ^ (v "w4" / 2) +
      2 ^ (v "w4" - v "w4" / 2) by omega),
    Nat.cast_sub (show v "w3" ≤ 2 ^ v "w3" by omega),
    Nat.cast_sub (show 1 ≤ 2 ^ v "w3" - v "w3" by omega)]
  ring

end FormalRV.Audit.Gidney2025.OnePrimeFramed
