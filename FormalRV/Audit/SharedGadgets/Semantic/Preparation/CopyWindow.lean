import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.Hoare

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
  · rw [ite_eq_left hlt, Nat.testBit_mod_two_pow]
    simp [hlt]
  · rw [ite_eq_right hlt]
    have hgt : p + 1 ≤ q := by omega
    -- above `p` the value is the shifted tail, and the shift composes
    rw [show Nat.xor (bitN x p) v + 2 * (x >>> (p+1))
           = 2^1 * (x >>> (p+1)) + Nat.xor (bitN x p) v from by ring,
        Nat.testBit_two_pow_mul_add _ (by simpa using! hb) (q - p)]
    rw [ite_eq_right (by omega), Nat.testBit_shiftRight]
    congr 1
    omega

/-- …and the AT-bit half: bit `p` becomes `x_p ⊕ v`. -/
theorem testBit_xorBitAtN_at (x p v : Nat) (hv : v < 2) :
    Nat.testBit (xorBitAtN x p v) p = xor (Nat.testBit x p) (decide (v = 1)) := by
  have hb : Nat.xor (bitN x p) v < 2 := by
    unfold bitN; cases Nat.testBit x p <;> interval_cases v <;> decide
  rw [xorBitAtN_group,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos p)) p,
      ite_eq_right (by omega),
      show Nat.xor (bitN x p) v + 2 * (x >>> (p+1))
         = 2^1 * (x >>> (p+1)) + Nat.xor (bitN x p) v from by ring,
      Nat.testBit_two_pow_mul_add _ (by simpa using! hb) (p - p),
      ite_eq_left (by omega)]
  unfold bitN
  cases hx : Nat.testBit x p <;> interval_cases v <;> simp [Nat.testBit] <;> decide

end FormalRV.Audit.GidneyEkera2021.SemanticProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

/-! ## §1b The `Nat` model of `copyWindow` — the arithmetic half of `copyWindowTo`, with no parse in it

Written first and kept separate on purpose: these are statements about `Nat`, so they can be read
and checked without any of the `.prog` machinery, and a fuel-bookkeeping mistake in the value chain
(§3) cannot silently change what they say.

    define copyWindow(0,   f, w, yBase, j, addrBase) = f
    define copyWindow(n+1, f, w, yBase, j, addrBase) =
             xorBitAt(copyWindow(n, …), copyTgt(addrBase, n), bit(f, copySrc(w, yBase, j, n)))

`xorBitAtN`, the `Nat` model of `xorBitAt` ("x with bit p replaced by `x_p ⊕ v`"), and its bit lemmas
are in `SharedGadgets/Semantic/Preparation/CopyWindow`, which this module imports. -/

/-- the `.prog`'s `copyWindow`, as a `Nat` function.  The recursion variable is the FIRST
argument and counts trips, exactly as the `define`'s `0` / `n+1` split does. -/
def copyWindowN (f w yBase j addrBase : Nat) : Nat → Nat
  | 0     => f
  | n + 1 => xorBitAtN (copyWindowN f w yBase j addrBase n) (addrBase + n)
               (bitN f (yBase + j * w + n))

/-- **WHAT `copyWindow` DOES TO EACH WIRE** — and it is the whole mathematical content of
the row.  Trip `i` XORs source bit `i` into target wire `addrBase + i`; every other wire is
untouched.

THE DISJOINTNESS `requires` IS LOAD-BEARING HERE AND NOWHERE ELSE: without it a later trip could
read a wire an earlier trip had already written, and `f`'s bit would not be the source. -/
theorem testBit_copyWindowN_off (f w yBase j addrBase : Nat) :
    ∀ (n q : Nat), (∀ i, i < n → q ≠ addrBase + i) →
      Nat.testBit (copyWindowN f w yBase j addrBase n) q = Nat.testBit f q := by
  intro n
  induction n with
  | zero => intro q _; rfl
  | succ m ih =>
      intro q hq
      show Nat.testBit (xorBitAtN (copyWindowN f w yBase j addrBase m) (addrBase + m) _) q = _
      rw [testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two f _) (hq m (by omega))]
      exact ih q (fun i hi => hq i (by omega))

theorem testBit_copyWindowN_at (f w yBase j addrBase : Nat) :
    ∀ (n i : Nat), i < n →
      Nat.testBit (copyWindowN f w yBase j addrBase n) (addrBase + i)
        = xor (Nat.testBit f (addrBase + i)) (Nat.testBit f (yBase + j * w + i)) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
      intro i hi
      show Nat.testBit (xorBitAtN (copyWindowN f w yBase j addrBase m) (addrBase + m)
             (bitN f (yBase + j * w + m))) (addrBase + i) = _
      by_cases him : i = m
      · subst him
        rw [testBit_xorBitAtN_at _ _ _ (bitN_lt_two f _),
            -- the accumulated value still carries `f`'s bit at the target, because earlier trips
            -- wrote only targets `addrBase + i'` with `i' < i`
            testBit_copyWindowN_off f w yBase j addrBase i (addrBase + i)
              (fun i' hi' => by omega)]
        unfold bitN
        cases Nat.testBit f (yBase + j * w + i) <;> simp
      · have hne : addrBase + i ≠ addrBase + m := by omega
        rw [testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two f _) hne]
        exact ih i (by omega)

end FormalRV.Audit.GidneyEkera2021.SemanticProof
