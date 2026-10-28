import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract

/-!
# The register swap as strided xor words

`swapBody` is the `xorRegS` body of a register swap with parameters `swapParams`; `swapRegSN` is its
word; `swap_word`: three xor cascades (target from control, control from target, target from
control) are the swap when the two strided registers are separated. Gidney2025's `accYSwapG` row and
GidneyEkera2021's swap rows meet these.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc)
open GEWordContract

/-! ### `accYSwapG` from three cascade rows -/

def swapBody : SExpr :=
  .app "xorRegS"
    [.app "xorRegS" [.var "z", .var "aBase", .var "aStride", .var "n",
        SExpr.xor (.app "getRegS" [.var "z", .var "aBase", .var "aStride", .var "n"])
          (.app "getRegS" [.var "z", .var "yBase", .var "yStride", .var "n"])],
      .var "yBase", .var "yStride", .var "n",
      SExpr.xor (.app "getRegS" [.var "z", .var "aBase", .var "aStride", .var "n"])
        (.app "getRegS" [.var "z", .var "yBase", .var "yStride", .var "n"])]

def swapParams : List String := ["z", "aBase", "aStride", "yBase", "yStride", "n"]

/-- the swap word: both registers xor their difference -/
def swapRegSN (z aB aS yB yS n : Nat) : Nat :=
  xorRegSN (xorRegSN z aB aS n (Nat.xor (getRegSN z aB aS n) (getRegSN z yB yS n))) yB yS n
    (Nat.xor (getRegSN z aB aS n) (getRegSN z yB yS n))

/-- three cascades are the swap, as strided register arithmetic -/
theorem swap_word {n aB aS yB yS : Nat} (haS : 0 < aS) (hyS : 0 < yS)
    (hsep : ∀ i j, i < n → j < n → aB + aS * i ≠ yB + yS * j) (z : Nat) :
    xorRegSN
        (xorRegSN (xorRegSN z yB yS n (getRegSN z aB aS n)) aB aS n
          (getRegSN (xorRegSN z yB yS n (getRegSN z aB aS n)) yB yS n))
        yB yS n
        (getRegSN (xorRegSN (xorRegSN z yB yS n (getRegSN z aB aS n)) aB aS n
          (getRegSN (xorRegSN z yB yS n (getRegSN z aB aS n)) yB yS n)) aB aS n) =
      swapRegSN z aB aS yB yS n := by
  have ya : ∀ j, j < n → ∀ i, i < n → yB + yS * j ≠ aB + aS * i :=
    fun j hj i hi h ↦ hsep i j hi hj h.symm
  apply Nat.eq_of_testBit_eq
  intro q
  unfold swapRegSN
  by_cases hA : ∃ i, i < n ∧ q = aB + aS * i
  · obtain ⟨i, hi, rfl⟩ := hA
    have hoffY : ∀ j, j < n → aB + aS * i ≠ yB + yS * j := fun j hj ↦ hsep i j hi hj
    simp only [xorRegSN_off hyS hoffY, xorRegSN_at haS hi, xorRegSN_at hyS hi,
      testBit_getRegSN, testBit_natXor, decide_eq_true hi, Bool.true_and]
    cases z.testBit (aB + aS * i) <;> cases z.testBit (yB + yS * i) <;> rfl
  by_cases hY : ∃ j, j < n ∧ q = yB + yS * j
  · obtain ⟨j, hj, rfl⟩ := hY
    have hoffA : ∀ i, i < n → yB + yS * j ≠ aB + aS * i := ya j hj
    simp only [xorRegSN_at hyS hj, xorRegSN_at haS hj, xorRegSN_off haS hoffA,
      xorRegSN_off hyS (fun j' hj' ↦ hsep j j' hj hj'), testBit_getRegSN, testBit_natXor,
      decide_eq_true hj, Bool.true_and]
    cases z.testBit (aB + aS * j) <;> cases z.testBit (yB + yS * j) <;> rfl
  · push_neg at hA hY
    simp only [xorRegSN_off hyS hY, xorRegSN_off haS hA]

end GEFullStatePilot
