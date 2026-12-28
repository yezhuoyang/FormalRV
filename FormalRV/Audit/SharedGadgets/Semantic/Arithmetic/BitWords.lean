import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent

/-!
# Bits as numbers, and words as sums of bits

A source `define` works on numbers, so a bit `b` appears there as `boolN b`, that is `0` or `1`. This
module gives the code `boolN`, its rules for `⊕` and `&&` (`boolN_xor`, `boolN_mul`,
`boolN_xor_mul`), the word of a bit function as the sum a source `Σ` evaluates to
(`bitWord_eq_foldl`), and the body `bitBody` of the source define `bit(e, k)`. No program is read.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.SemanticProof

open FormalRV.QParamSpec.BasisRail

/-- the `Nat` a `Bool` occupies in an `SExpr` position. -/
def boolN (b : Bool) : Nat := if b then 1 else 0

theorem bitN_eq_boolN (x k : Nat) : bitN x k = boolN (Nat.testBit x k) := rfl

theorem boolN_xor (a b : Bool) : Nat.xor (boolN a) (boolN b) = boolN (xor a b) := by
  cases a <;> cases b <;> rfl

theorem boolN_mul (a b : Bool) : boolN a * boolN b = boolN (a && b) := by
  cases a <;> cases b <;> rfl

/-- the one `Bool`↔`Nat` step the recursion takes: `⊕` on bits is `Nat.xor` on their codes, and
`&&` is multiplication.  `*` is only `&&` because both factors are `0` or `1`. -/
theorem boolN_xor_mul (a b c : Bool) :
    Nat.xor (boolN a) (boolN b * boolN c) = boolN (xor a (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- the `List.range` fold `valN_sum` hands back is `Rail.bitWord`. -/
theorem bitWord_eq_foldl (b : Nat → Bool) : ∀ w,
    bitWord b w = (List.range w).foldl (fun acc j => acc + boolN (b j) * 2 ^ j) 0 := by
  intro w
  simpa only [boolN, ite_mul, one_mul, zero_mul] using
    FormalRV.QParamSpec.BasisReadoutEvent.bitWord_eq_foldl b w

end FormalRV.Audit.SharedGadgets.SemanticProof

namespace FormalRV.Audit.SharedGadgets.QclaTreeWords

open FormalRV.QParamSpec

/-- The body of `define bit(e, k) = (e >> k) % 2`. -/
abbrev bitBody : SExpr := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2)

end FormalRV.Audit.SharedGadgets.QclaTreeWords
