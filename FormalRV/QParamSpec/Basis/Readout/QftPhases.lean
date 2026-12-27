import FormalRV.Arithmetic.BitReverseVal
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QPE.QPE

/-!
# Inverse-QFT phases and bit reversal

The bit reversal `revN` (`revBitsN_eq_fb`, `testBit_revN`) and the low-bit xor `xorLow`, in namespace
`FormalRV.QParamSpec.CorpusShor`; and, in namespace `FormalRV.QParamSpec.QftInv`, the phase
`ph a m = e^{-2πi·a/2^m}` with its laws (`ph_add`, `ph_turn`, `ph_shift`, `ph_double`, `ph_half`),
one controlled-rotation rung of the inverse QFT (`rungCell`), the bit calculus of a band value
`y + 2^i * W` (`tb_lo`, `tb_hi`, `tb_band`) and the recursion `revN_succ`. The inverse-QFT ladder
(`IQFTLadder`), the semiclassical readout kernel and the full-state inverse-QFT amplitudes are stated
with them.
-/

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ### Low-bit xor -/

def xorLow : Nat → Nat → Nat → Nat
  | 0,     u, _ => u
  | k + 1, u, C => if Nat.testBit C k then (xorLow k u C) ^^^ 2^k else xorLow k u C

/-! ### Bit reversal -/

def revBitsN : Nat → Nat → Nat → Nat
  | 0,     _, _ => 0
  | k + 1, w, x => revBitsN k w x + (bitN x k) * 2^(w - 1 - k)

def revN (w x : Nat) : Nat := revBitsN w w x

/-- The high-first accumulator `revBitsN` is `funbool_to_nat`'s low-first one, scaled by
`2^(n-k)`: `revBitsN` adds `bit(x,k) * 2^(n-1-k)` at a descending exponent, `funbool_to_nat`
doubles and appends at the bottom. -/
theorem revBitsN_eq_fb (n x : Nat) : ∀ k, k ≤ n →
    revBitsN k n x = 2^(n-k) * funbool_to_nat k (fun j => Nat.testBit x j) := by
  intro k
  induction k with
  | zero => intro _; simp [revBitsN]
  | succ m ih =>
      intro hm
      show revBitsN m n x + (bitN x m) * 2^(n - 1 - m) = _
      rw [ih (by omega), funbool_to_nat_succ]
      have he : n - m = (n - (m+1)) + 1 := by omega
      rw [he, pow_succ]
      unfold bitN
      have he2 : n - 1 - m = n - (m+1) := by omega
      rw [he2]
      by_cases hb : Nat.testBit x m
      · rw [ite_eq_left hb]; ring
      · rw [ite_eq_right hb]; ring

theorem revN_eq_bitReverseVal (n x : Nat) : revN n x = bitReverseVal n x := by
  unfold revN bitReverseVal
  rw [revBitsN_eq_fb n x n (le_refl n)]
  simp

theorem testBit_revN (n x j : Nat) (hj : j < n) :
    Nat.testBit (revN n x) j = Nat.testBit x (n - 1 - j) := by
  rw [revN_eq_bitReverseVal]
  exact bitReverseVal_testBit n x j hj

end FormalRV.QParamSpec.CorpusShor

namespace FormalRV.QParamSpec.QftInv

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor (revN revBitsN revBitsN_eq_fb)

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ### One rung of the inverse QFT -/

/-- one rung: `ctrl base+s : Rz(base+i, i-s)`. -/
noncomputable def rungCell (dim base i : Nat) (s : Nat) : BaseCom dim :=
  Com.embedU (BaseUCom.controlled_Rz (base + s) (base + i) (-(Real.pi / (2 : ℝ) ^ (i - s))))

/-! ### The phase `ph a m = e^{-2πi·a/2^m}` -/

noncomputable def ph (a m : Nat) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ) / ((2 : ℂ) ^ m))

theorem ph_zero (m : Nat) : ph 0 m = 1 := by
  simp [ph]

theorem ph_add (a b m : Nat) : ph (a + b) m = ph a m * ph b m := by
  rw [ph, ph, ph, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `e^{-2πi·c} = 1`: a whole number of turns. -/
theorem ph_turn (c m : Nat) : ph (2 ^ m * c) m = 1 := by
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [ph]
  have : -(2 * (Real.pi : ℂ) * Complex.I) * ((2 ^ m * c : Nat) : ℂ) / ((2 : ℂ) ^ m)
      = ((-(c : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem ph_shift (a c m : Nat) : ph (a + 2 ^ m * c) m = ph a m := by
  rw [ph_add, ph_turn, mul_one]

/-- one level down: `e^{-2πi·2a/2^{m+1}} = e^{-2πi·a/2^m}`. -/
theorem ph_double (a m : Nat) : ph (2 * a) (m + 1) = ph a m := by
  rw [ph, ph]
  congr 1
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  field_simp
  ring

/-! ### Bits of a band value `y + 2^i * W` -/

theorem tb_lo (y W i t : Nat) (h : t < i) :
    Nat.testBit (y + 2 ^ i * W) t = Nat.testBit y t := by
  have hpow : (2 : Nat) ^ i * W = 2 ^ t * (2 ^ (i - t) * W) := by
    rw [← Nat.mul_assoc, ← pow_add]
    congr 2
    omega
  obtain ⟨d, hd⟩ : ∃ d, i - t = d + 1 := ⟨i - t - 1, by omega⟩
  have h2 : (2 : Nat) ^ (i - t) * W = 2 * (2 ^ d * W) := by
    rw [hd, pow_succ]
    ring
  have key : (y + 2 ^ i * W) / 2 ^ t % 2 = y / 2 ^ t % 2 := by
    rw [hpow, Nat.add_mul_div_left _ _ (show 0 < (2:Nat) ^ t by positivity), h2,
        Nat.add_mul_mod_self_left]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, key]

theorem tb_hi (y W i u : Nat) (hy : y < 2 ^ i) :
    Nat.testBit (y + 2 ^ i * W) (i + u) = Nat.testBit W u := by
  have key : (y + 2 ^ i * W) / 2 ^ (i + u) % 2 = W / 2 ^ u % 2 := by
    rw [pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (show 0 < (2:Nat) ^ i by positivity),
        Nat.div_eq_of_lt hy, Nat.zero_add]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, key]

/-- `0`/`1` as a natural number. -/
def bnat (b : Bool) : Nat := if b then 1 else 0

theorem tb_band (y W i t : Nat) (hy : y < 2 ^ i) :
    Nat.testBit (y + 2 ^ i * W) t
      = if t < i then Nat.testBit y t else Nat.testBit W (t - i) := by
  by_cases h : t < i
  · rw [ite_eq_left h, tb_lo y W i t h]
  · rw [ite_eq_right h, show t = i + (t - i) from by omega, tb_hi y W i _ hy]
    congr 1
    omega

theorem ph_half (i : Nat) : ph (2 ^ i) (i + 1) = -1 := by
  rw [ph]
  have hpi : -(2 * (Real.pi : ℂ) * Complex.I) * ((2 ^ i : Nat) : ℂ) / ((2 : ℂ) ^ (i + 1))
      = -((Real.pi : ℂ) * Complex.I) := by
    have h2 : ((2 : ℂ) ^ i) ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    rw [pow_succ]
    field_simp
  rw [hpi, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- `rev` at width `i+1` is `2·rev(i) + bitᵢ` — the `revBits` recursion, read off
    `revBitsN_eq_fb`. -/
theorem revN_succ (i v : Nat) : revN (i + 1) v = 2 * revN i v + bnat (Nat.testBit v i) := by
  have h1 : revBitsN (i + 1) (i + 1) v
      = revBitsN i (i + 1) v + bitN v i * 2 ^ (i + 1 - 1 - i) := rfl
  have h2 : revBitsN i (i + 1) v = 2 ^ (i + 1 - i) * funbool_to_nat i (fun j => Nat.testBit v j) :=
    revBitsN_eq_fb (i + 1) v i (by omega)
  have h3 : revBitsN i i v = 2 ^ (i - i) * funbool_to_nat i (fun j => Nat.testBit v j) :=
    revBitsN_eq_fb i v i (le_refl i)
  have hbit : bitN v i = bnat (Nat.testBit v i) := by
    unfold bitN bnat
    rw [Nat.testBit_eq_decide_div_mod_eq]
  show revBitsN (i + 1) (i + 1) v = 2 * revBitsN i i v + bnat (Nat.testBit v i)
  have e1 : i + 1 - 1 - i = 0 := by omega
  have e2 : i + 1 - i = 1 := by omega
  have e3 : i - i = 0 := by omega
  rw [h1, h2, h3, hbit, e1, e2, e3]
  ring

end FormalRV.QParamSpec.QftInv
