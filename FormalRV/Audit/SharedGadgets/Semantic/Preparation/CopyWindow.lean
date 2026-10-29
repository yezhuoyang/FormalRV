import FormalRV.QParamSpec.Basis.Rail

/-!
# The `xorBitAt` define as a natural number

This module states the `Nat` model `xorBitAtN` of the header define `xorBitAt` of `GE2021.shared.prog` (`x` with bit `p`
replaced by `x_p ⊕ v`, written out arithmetically) and its bit lemmas: the regrouping `xorBitAtN_group`, and
that it touches bit `p` and nothing else (`testBit_xorBitAtN_at`, `testBit_xorBitAtN_off`). GidneyEkera2021's
`Preparation/CopyWindow` builds the `copyWindowTo` model on it, and the position registers of
`FullState/Core/WordContract` use it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

/-! ## §1b The `Nat` model of `xorBitAt`, with no parse in it

    define xorBitAt(x, p, v)  = x%2^p + 2^p*(bit(x, p) ⊕ v) + 2^(p+1)*(x >> (p+1))

`xorBitAt` is "x with bit p replaced by `x_p ⊕ v`" written out in arithmetic, and the three summands
occupy disjoint bit ranges (below `p`, exactly `p`, above `p`); `Nat.testBit_two_pow_mul_add` reads them. -/

/-- the `.prog`'s `xorBitAt`, as a `Nat` function.  Transcribed operator-for-operator, NOT
simplified to `x ^^^ (v * 2^p)` — the row must be about what the artifact says. -/
def xorBitAtN (x p v : Nat) : Nat :=
  x % 2^p + 2^p * (Nat.xor (bitN x p) v) + 2^(p+1) * (x >>> (p+1))

/-- the regrouping that makes the three summands one `2^p * _ + lo`, which is the shape
`Nat.testBit_two_pow_mul_add` consumes. -/
theorem xorBitAtN_group (x p v : Nat) :
    xorBitAtN x p v = 2^p * (Nat.xor (bitN x p) v + 2 * (x >>> (p+1))) + x % 2^p := by
  unfold xorBitAtN
  have h : (2:Nat)^(p+1) = 2^p * 2 := by rw [pow_succ]
  rw [h]; ring

/-- **`xorBitAt` TOUCHES BIT `p` AND NOTHING ELSE** — the off-bit half. -/
theorem testBit_xorBitAtN_off (x p v q : Nat) (hv : v < 2) (hq : q ≠ p) :
    Nat.testBit (xorBitAtN x p v) q = Nat.testBit x q := by
  have hb : Nat.xor (bitN x p) v < 2 := by
    unfold bitN; cases Nat.testBit x p <;> interval_cases v <;> decide
  rw [xorBitAtN_group,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos p)) q]
  by_cases hlt : q < p
  · rw [if_pos hlt, Nat.testBit_mod_two_pow]
    simp [hlt]
  · rw [if_neg hlt]
    have hgt : p + 1 ≤ q := by omega
    -- above `p` the value is the shifted tail, and the shift composes
    rw [show Nat.xor (bitN x p) v + 2 * (x >>> (p+1))
           = 2^1 * (x >>> (p+1)) + Nat.xor (bitN x p) v from by ring,
        Nat.testBit_two_pow_mul_add _ (by simpa using hb) (q - p)]
    rw [if_neg (by omega), Nat.testBit_shiftRight]
    congr 1
    omega

/-- …and the AT-bit half: bit `p` becomes `x_p ⊕ v`. -/
theorem testBit_xorBitAtN_at (x p v : Nat) (hv : v < 2) :
    Nat.testBit (xorBitAtN x p v) p = xor (Nat.testBit x p) (decide (v = 1)) := by
  have hb : Nat.xor (bitN x p) v < 2 := by
    unfold bitN; cases Nat.testBit x p <;> interval_cases v <;> decide
  rw [xorBitAtN_group,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos p)) p,
      if_neg (by omega),
      show Nat.xor (bitN x p) v + 2 * (x >>> (p+1))
         = 2^1 * (x >>> (p+1)) + Nat.xor (bitN x p) v from by ring,
      Nat.testBit_two_pow_mul_add _ (by simpa using hb) (p - p),
      if_pos (by omega)]
  unfold bitN
  cases hx : Nat.testBit x p <;> interval_cases v <;> simp [Nat.testBit] <;> decide

end FormalRV.Audit.GidneyEkera2021.SemanticProof
