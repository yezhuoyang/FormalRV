import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureState

/-!
# The readout phase at full precision is the Fourier kernel of the record word

(Finding S2, stage 6: the exact part of theorem T7, and the evidence of finding S14.)

`gQftMeasure` reads a data word `x` of `w` bits into the record word `r`, stage `u` measuring
data wire `w - 1 - u` into record `u`, with the parsed phase `qftReadPhase(w, g, r, x)`
(`HoareQftMeasureState.P`). With at least as many gradient bits as data bits (`w ≤ g`) no
rotation is truncated, and

* `term_eq`: stage `u` contributes `2^(g-1-u) * (r mod 2^(u+1))`;
* `P_kernel`: `2^w * P = 2^g * x * r` up to a multiple of `2^(g+w)`;
* `ω_P_kernel`: the phase is `ω(P) = exp(2πi · x · r / 2^w)`.

So the amplitude of the record word `r` on the data word `x` is the Fourier kernel at the
frequency `r` itself: record bit `u` is bit `u` of the frequency, least significant first, which
is how `keyL`/`bitWord` read the records. (With `g < w` the stages `d ≥ g` are dropped; that is
the approximation T7 bounds, and it does not reorder the bits.)

**Finding S14.** The top's parsed `outcomes` event (`TopDist.goodM`, from
`wordRev(mx, c[cb, cb + mx))` in `main.spec.prog`) evaluates the Ekerå–Håstad good-pair
predicate at `bitReverseVal` of the two readout words, while `idealMass`/`ehProb` take the
frequency itself. By this module the readout word is already the frequency, so the event is read
bit-reversed. See docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md, S14.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareQftMeasureState

open scoped BigOperators
open Finset

/-- a bit, as the remainder of the shifted word -/
theorem bitN_eq_div_mod (n i : Nat) : bitN n i = n / 2 ^ i % 2 := by
  rw [← Nat.toNat_testBit, bitN]
  cases n.testBit i <;> rfl

/-- the binary expansion of the low `w` bits -/
theorem sum_bitN_two_pow (n : Nat) : ∀ w, ∑ v ∈ range w, bitN n v * 2 ^ v = n % 2 ^ w
  | 0 => by simp [Nat.mod_one]
  | w + 1 => by
      rw [sum_range_succ, sum_bitN_two_pow n w, pow_succ, Nat.mod_mul, bitN_eq_div_mod,
        Nat.mul_comm (n / 2 ^ w % 2)]

/-- the same, read from the top bit down -/
theorem sum_bitN_two_pow_reflect (n w : Nat) :
    ∑ u ∈ range w, bitN n (w - 1 - u) * 2 ^ (w - 1 - u) = n % 2 ^ w := by
  rw [sum_range_reflect (fun v ↦ bitN n v * 2 ^ v) w, sum_bitN_two_pow]

/-- ★ At full precision (`u < g`) the phase word of stage `u` is the record word's low `u + 1`
bits, shifted to the top of the gradient: `2^(g-1-u) * (r mod 2^(u+1))`. -/
theorem term_eq (Q : Inst) (u : Nat) (hu : u < Q.g) :
    term Q u = 2 ^ (Q.g - 1 - u) * (Q.r % 2 ^ (u + 1)) := by
  have hmin : min Q.g (u + 1) = u + 1 := by omega
  have h1 : term Q u = ∑ d ∈ range (u + 1), bitN Q.r (u - d) * 2 ^ (Q.g - d - 1) := by
    unfold term a
    rw [hmin, sum_range_succ' (fun d ↦ bitN Q.r (u - d) * 2 ^ (Q.g - d - 1)),
      sum_range_succ' (fun d ↦ if d = 0 then 0 else bitN Q.r (u - d) * 2 ^ (Q.g - d - 1))]
    simp only [Nat.add_one_ne_zero, if_false, if_true, Nat.sub_zero, add_zero]
    ring
  rw [h1, ← sum_bitN_two_pow Q.r (u + 1), mul_sum,
    ← sum_range_reflect (fun v ↦ 2 ^ (Q.g - 1 - u) * (bitN Q.r v * 2 ^ v)) (u + 1)]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd' : d ≤ u := by have := mem_range.mp hd; omega
  have he : Q.g - d - 1 = Q.g - 1 - u + (u + 1 - 1 - d) := by omega
  rw [show u + 1 - 1 - d = u - d by omega] at he ⊢
  rw [he, pow_add]
  ring

/-- ★★ **At full precision the readout phase is the Fourier kernel of the record word.** With
at least as many gradient bits as data bits, `2^w * qftReadPhase(w, g, r, x)` is
`2^g * (x mod 2^w) * r` up to a multiple of `2^(g+w)`: the phase `ω(P)` is
`exp(2πi · x · r / 2^w)`, the record word `r` itself being the frequency. -/
theorem P_kernel (Q : Inst) (x : Nat) (hg : Q.w ≤ Q.g) :
    P Q 0 x * 2 ^ Q.w +
        2 ^ (Q.g + Q.w) * ∑ u ∈ range Q.w, bitN x (Q.w - 1 - u) * (Q.r / 2 ^ (u + 1)) =
      x % 2 ^ Q.w * Q.r * 2 ^ Q.g := by
  unfold P
  rw [← sum_bitN_two_pow_reflect x Q.w, Nat.sub_zero, sum_mul, sum_mul, sum_mul, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' : u < Q.w := mem_range.mp hu
  rw [Nat.zero_add, term_eq Q u (by omega)]
  have hsplit : Q.r % 2 ^ (u + 1) + 2 ^ (u + 1) * (Q.r / 2 ^ (u + 1)) = Q.r :=
    Nat.mod_add_div _ _
  have hAB : (2 : Nat) ^ (Q.w - 1 - u) * 2 ^ Q.g = 2 ^ (Q.g - 1 - u) * 2 ^ Q.w := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hABC : (2 : Nat) ^ (Q.g + Q.w) = 2 ^ (Q.g - 1 - u) * 2 ^ Q.w * 2 ^ (u + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc bitN x (Q.w - 1 - u) * (2 ^ (Q.g - 1 - u) * (Q.r % 2 ^ (u + 1))) * 2 ^ Q.w +
        2 ^ (Q.g + Q.w) * (bitN x (Q.w - 1 - u) * (Q.r / 2 ^ (u + 1)))
      = bitN x (Q.w - 1 - u) * (2 ^ (Q.g - 1 - u) * 2 ^ Q.w) *
          (Q.r % 2 ^ (u + 1) + 2 ^ (u + 1) * (Q.r / 2 ^ (u + 1))) := by rw [hABC]; ring
    _ = bitN x (Q.w - 1 - u) * 2 ^ (Q.w - 1 - u) * Q.r * 2 ^ Q.g := by rw [hsplit, ← hAB]; ring

/-- ★★ the same on the phase: `ω(P) = exp(2πi · (x mod 2^w) · r / 2^w)` -/
theorem ω_P_kernel (Q : Inst) (x : Nat) (hg : Q.w ≤ Q.g) :
    ω Q (P Q 0 x : ℤ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x % 2 ^ Q.w * Q.r : ℕ) : ℂ) /
        (2 : ℂ) ^ Q.w) := by
  have hk := congrArg (fun n : ℕ ↦ (n : ℂ)) (P_kernel Q x hg)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hk
  set K : ℕ := ∑ u ∈ range Q.w, bitN x (Q.w - 1 - u) * (Q.r / 2 ^ (u + 1)) with hK
  have h2g : ((2 : ℂ) ^ Q.g) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2w : ((2 : ℂ) ^ Q.w) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hP : ((P Q 0 x : ℤ) : ℂ) = ((P Q 0 x : ℕ) : ℂ) := Int.cast_natCast _
  have hP' : ((P Q 0 x : ℕ) : ℂ) / (2 : ℂ) ^ Q.g =
      ((x % 2 ^ Q.w : ℕ) : ℂ) * (Q.r : ℂ) / (2 : ℂ) ^ Q.w - (K : ℂ) := by
    rw [pow_add] at hk
    rw [div_eq_iff h2g, sub_mul, div_mul_eq_mul_div, eq_sub_iff_add_eq, eq_div_iff h2w]
    linear_combination hk
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((P Q 0 x : ℤ) : ℂ) / (2 : ℂ) ^ Q.g =
      2 * (Real.pi : ℂ) * Complex.I * ((x % 2 ^ Q.w * Q.r : ℕ) : ℂ) / (2 : ℂ) ^ Q.w -
        (K : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [mul_div_assoc, hP, hP']
    push_cast
    ring
  unfold ω
  rw [harg, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

#verify_clean sum_bitN_two_pow
#verify_clean term_eq
#verify_clean P_kernel
#verify_clean ω_P_kernel

end FormalRV.Audit.Gidney2025.HoareQftMeasureState
