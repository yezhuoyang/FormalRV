import FormalRV.QParamSpec.Basis.Probability.PureEventSqrt

/-!
# Adaptive phase readouts: isometry and distance

A semiclassical Fourier readout measures a `w`-bit data word one bit at a time, top bit first.
Stage `u` rotates data bit `w - 1 - u` by a phase that may depend on the earlier outcomes, applies
a Hadamard and measures, giving outcome bit `u`. Its amplitude on the data word `x` for the
outcome word `r` is `kern w c r x`: the product over the stages `u < w` of
`(-1)^(r_u) · c u (r mod 2^u)` when data bit `w - 1 - u` is set (and `1` when it is clear), over
`√2^w`. The phase table `c u p` is any function of the stage and of the word `p` of earlier
outcomes.

For every table of unit phases the readout preserves the squared norm of its input
(`kern_iso`), and two tables whose stage-`u` phases differ by at most `ε u`, whatever the earlier
outcomes, give readouts at operator distance at most `Σ_u ε u` (`kern_dist`). An entrywise bound on
the amplitudes would lose a factor `2^(w/2)`; the proof peels the first measured bit instead.

`two_register` is the same distance for two readouts in sequence on two data words: the form the
Gidney 2025 audit needs for its banded readout (finding S2 of
docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md, theorem T7 of
docs/design/GIDNEY2025_S2_REPAIR.md). `kern_eq_prod` is the kernel as a product over its stages,
`fourierK` the exact Fourier kernel the audit compares its readout with, and `normSq_exp_sub_exp_le`
the distance of two phases by their angles. The last section turns the operator distance into a
distance of event masses: `sum_normSq_classes` (class sums as a Gram sum), `classAmp` and
`sqrt_classMass_sub_le` (two pairs of readouts at operator distance `E` give roots of event masses
within `E`, for class inputs of total squared norm at most one). Finite sums only; no program
object.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisAdaptiveReadout

open scoped BigOperators
open Finset
open Complex (normSq)
open FormalRV.QParamSpec.BasisPureEventDistance (sqrt_sum_normSq_le_add sqrt_event_sub_le)

/-! ## Sums over a range of size `2^(w+1)` and `a * b` -/

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ∑ r ∈ range (2 * n), f r = ∑ r ∈ range n, (f (2 * r) + f (2 * r + 1))
  | 0 => by simp
  | n + 1 => by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        sum_range_two_mul f n, sum_range_succ, add_assoc]

/-- split by the lowest bit -/
theorem sum_range_pow_succ_low {M : Type*} [AddCommMonoid M] (f : ℕ → M) (w : ℕ) :
    ∑ r ∈ range (2 ^ (w + 1)), f r = ∑ r ∈ range (2 ^ w), (f (2 * r) + f (2 * r + 1)) := by
  rw [pow_succ, mul_comm]
  exact sum_range_two_mul f _

/-- split by the top bit -/
theorem sum_range_pow_succ_high {M : Type*} [AddCommMonoid M] (f : ℕ → M) (w : ℕ) :
    ∑ x ∈ range (2 ^ (w + 1)), f x = ∑ x ∈ range (2 ^ w), (f x + f (2 ^ w + x)) := by
  rw [show 2 ^ (w + 1) = 2 ^ w + 2 ^ w by ring, sum_range_add, sum_add_distrib]

/-- a range of size `a * b` as `b` blocks of size `a` -/
theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (a : ℕ) (f : ℕ → M) :
    ∀ b, ∑ m ∈ range (a * b), f m = ∑ r2 ∈ range b, ∑ r1 ∈ range a, f (r1 + a * r2)
  | 0 => by simp
  | b + 1 => by
      rw [mul_add_one, sum_range_add, sum_range_succ, sum_range_mul_split a f b]
      congr 1
      exact sum_congr rfl fun r1 _ => by rw [add_comm]

/-! ## The kernel -/

/-- the phase table seen by the stages after the first, once the first outcome is `b` -/
def shiftC (c : ℕ → ℕ → ℂ) (b : ℕ) : ℕ → ℕ → ℂ := fun u p => c (u + 1) (b + 2 * p)

/-- one stage's factor: outcome bit, then data bit -/
def stage (c : ℂ) : Bool → Bool → ℂ
  | _, false => 1
  | false, true => c
  | true, true => -c

/-- Conjugating a stage phase conjugates its amplitude, without changing either bit. -/
theorem stage_star (c : ℂ) (outcome data : Bool) :
    stage (star c) outcome data = star (stage c outcome data) := by
  cases outcome <;> cases data <;> simp [stage]

/-- the amplitude of the outcome word `r` on the data word `x` after `w` adaptive stages with
the phase table `c` -/
noncomputable def kern : ℕ → (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ
  | 0, _, _, _ => 1
  | w + 1, c, r, x =>
      stage (c 0 0) (r.testBit 0) (x.testBit w) / (Real.sqrt 2 : ℂ) *
        kern w (shiftC c (r % 2)) (r / 2) (x % 2 ^ w)

theorem kern_succ (w : ℕ) (c : ℕ → ℕ → ℂ) (r x : ℕ) :
    kern (w + 1) c r x = stage (c 0 0) (r.testBit 0) (x.testBit w) / (Real.sqrt 2 : ℂ) *
      kern w (shiftC c (r % 2)) (r / 2) (x % 2 ^ w) := rfl

theorem testBit_zero_even (r : ℕ) : (2 * r).testBit 0 = false := by
  have h : 2 * r % 2 = 0 := by omega
  rw [Nat.testBit_zero, h]
  rfl

theorem testBit_zero_odd (r : ℕ) : (2 * r + 1).testBit 0 = true := by
  have h : (2 * r + 1) % 2 = 1 := by omega
  rw [Nat.testBit_zero, h]
  rfl

theorem kern_even_lo (w : ℕ) (c : ℕ → ℕ → ℂ) (r x : ℕ) (hx : x < 2 ^ w) :
    kern (w + 1) c (2 * r) x = kern w (shiftC c 0) r x / (Real.sqrt 2 : ℂ) := by
  rw [kern_succ, testBit_zero_even, Nat.testBit_lt_two_pow hx, Nat.mod_eq_of_lt hx,
    show 2 * r % 2 = 0 by omega, show 2 * r / 2 = r by omega]
  show (1 : ℂ) / (Real.sqrt 2 : ℂ) * kern w (shiftC c 0) r x = _
  ring

theorem kern_even_hi (w : ℕ) (c : ℕ → ℕ → ℂ) (r x : ℕ) (hx : x < 2 ^ w) :
    kern (w + 1) c (2 * r) (2 ^ w + x) =
      c 0 0 * kern w (shiftC c 0) r x / (Real.sqrt 2 : ℂ) := by
  rw [kern_succ, testBit_zero_even, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx,
    Nat.add_mod_left, Nat.mod_eq_of_lt hx, show 2 * r % 2 = 0 by omega,
    show 2 * r / 2 = r by omega]
  show c 0 0 / (Real.sqrt 2 : ℂ) * kern w (shiftC c 0) r x = _
  ring

theorem kern_odd_lo (w : ℕ) (c : ℕ → ℕ → ℂ) (r x : ℕ) (hx : x < 2 ^ w) :
    kern (w + 1) c (2 * r + 1) x = kern w (shiftC c 1) r x / (Real.sqrt 2 : ℂ) := by
  rw [kern_succ, testBit_zero_odd, Nat.testBit_lt_two_pow hx, Nat.mod_eq_of_lt hx,
    show (2 * r + 1) % 2 = 1 by omega, show (2 * r + 1) / 2 = r by omega]
  show (1 : ℂ) / (Real.sqrt 2 : ℂ) * kern w (shiftC c 1) r x = _
  ring

theorem kern_odd_hi (w : ℕ) (c : ℕ → ℕ → ℂ) (r x : ℕ) (hx : x < 2 ^ w) :
    kern (w + 1) c (2 * r + 1) (2 ^ w + x) =
      -(c 0 0 * kern w (shiftC c 1) r x) / (Real.sqrt 2 : ℂ) := by
  rw [kern_succ, testBit_zero_odd, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx,
    Nat.add_mod_left, Nat.mod_eq_of_lt hx, show (2 * r + 1) % 2 = 1 by omega,
    show (2 * r + 1) / 2 = r by omega]
  show -(c 0 0) / (Real.sqrt 2 : ℂ) * kern w (shiftC c 1) r x = _
  ring

/-- **The kernel as a product over its stages.** Stage `u` reads data bit `w - 1 - u` and
outcome bit `u`, with the phase the table gives at the earlier outcomes `r mod 2^u`. -/
theorem kern_eq_prod : ∀ (w : ℕ) (c : ℕ → ℕ → ℂ) (r x : ℕ),
    kern w c r x =
      (∏ u ∈ range w, stage (c u (r % 2 ^ u)) (r.testBit u) (x.testBit (w - 1 - u))) /
        (Real.sqrt 2 : ℂ) ^ w
  | 0, c, r, x => by simp [kern]
  | w + 1, c, r, x => by
      have hterm : ∀ u ∈ range w,
          stage (shiftC c (r % 2) u (r / 2 % 2 ^ u)) ((r / 2).testBit u)
              ((x % 2 ^ w).testBit (w - 1 - u)) =
            stage (c (u + 1) (r % 2 ^ (u + 1))) (r.testBit (u + 1))
              (x.testBit (w + 1 - 1 - (u + 1))) := by
        intro u hu
        have hu' := mem_range.mp hu
        have h1 : r % 2 + 2 * (r / 2 % 2 ^ u) = r % 2 ^ (u + 1) := by
          rw [pow_succ', Nat.mod_mul]
        have h2 : (r / 2).testBit u = r.testBit (u + 1) := Nat.testBit_div_two r u
        have h3 : (x % 2 ^ w).testBit (w - 1 - u) = x.testBit (w - 1 - u) := by
          have hlt : w - 1 - u < w := by omega
          simp [Nat.testBit_mod_two_pow, hlt]
        have h4 : w + 1 - 1 - (u + 1) = w - 1 - u := by omega
        show stage (c (u + 1) (r % 2 + 2 * (r / 2 % 2 ^ u))) _ _ = _
        rw [h1, h2, h3, h4]
      have h0 : stage (c 0 (r % 2 ^ 0)) (r.testBit 0) (x.testBit (w + 1 - 1 - 0)) =
          stage (c 0 0) (r.testBit 0) (x.testBit w) := by
        rw [pow_zero, Nat.mod_one, Nat.add_sub_cancel, Nat.sub_zero]
      rw [kern_succ, kern_eq_prod w, prod_range_succ', prod_congr rfl hterm, h0, pow_succ]
      ring

/-- Complex conjugation of all adaptive phases conjugates the whole kernel.
The input and outcome words keep their existing order. -/
theorem kern_star (w : Nat) (c : Nat → Nat → ℂ) (r x : Nat) :
    kern w (fun u p ↦ star (c u p)) r x = star (kern w c r x) := by
  rw [kern_eq_prod, kern_eq_prod, star_div₀, star_pow, star_prod]
  have hreal : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  rw [hreal]
  congr 1
  apply Finset.prod_congr rfl
  intro u _
  exact stage_star _ _ _

/-- The adaptive kernel accumulates any dyadic phase character. The history `h`
occupies the first `s` outcome positions; the remaining word keeps its existing order. -/
theorem kern_phase_character (φ : Nat → Nat → ℂ)
    (hzero : ∀ m, φ 0 m = 1)
    (hadd : ∀ a b m, φ (a + b) m = φ a m * φ b m)
    (hshift : ∀ a b m, φ (a + 2 ^ m * b) m = φ a m)
    (hdouble : ∀ a m, φ (2 * a) (m + 1) = φ a m)
    (hhalf : ∀ m, φ (2 ^ m) (m + 1) = -1)
    (w s h r x : Nat) :
    kern w (fun u p ↦ φ (h + 2 ^ s * p) (s + u + 1)) r x =
      φ ((h + 2 ^ s * r) * (x % 2 ^ w)) (s + w) / (Real.sqrt 2 : ℂ) ^ w := by
  have lift : ∀ k a n, φ (2 ^ k * a) (n + k) = φ a n := by
    intro k
    induction k with
    | zero => intro a n; simp
    | succ k ih =>
        intro a n
        rw [pow_succ', Nat.mul_assoc, show n + (k + 1) = (n + k) + 1 by omega,
          hdouble, ih]
  induction w generalizing s h r x with
  | zero => simp only [kern, pow_zero, Nat.mod_one, Nat.mul_zero, hzero, div_one]
  | succ w ih =>
      rw [kern_succ]
      have hsh : shiftC (fun u p ↦ φ (h + 2 ^ s * p) (s + u + 1)) (r % 2) =
          (fun u p ↦ φ (h + 2 ^ s * (r % 2) + 2 ^ (s + 1) * p) (s + 1 + u + 1)) := by
        funext u p
        simp only [shiftC, pow_succ]
        congr 1 <;> ring
      rw [hsh, ih]
      have hhist : h + 2 ^ s * (r % 2) + 2 ^ (s + 1) * (r / 2) = h + 2 ^ s * r := by
        rw [pow_succ]
        calc
          _ = h + 2 ^ s * (r % 2 + 2 * (r / 2)) := by ring
          _ = _ := by rw [Nat.mod_add_div]
      rw [hhist, Nat.mod_mod, show s + 1 + w = s + (w + 1) by omega]
      simp only [Nat.mul_zero, Nat.add_zero]
      have hfirst : stage (φ h (s + 1)) (r.testBit 0) true =
          φ (h + 2 ^ s * r) (s + 1) := by
        have hp : φ (h + 2 ^ s * r) (s + 1) = φ (h + 2 ^ s * (r % 2)) (s + 1) := by
          rw [← hhist, hshift]
        rw [hp]
        rcases Nat.mod_two_eq_zero_or_one r with hr | hr
        · simp [Nat.testBit_zero, hr, stage]
        · simp [Nat.testBit_zero, hr, stage, hadd, hhalf]
      have hx : x % 2 ^ (w + 1) =
          x % 2 ^ w + 2 ^ w * (if x.testBit w then 1 else 0) := by
        have hb : x / 2 ^ w % 2 = (if x.testBit w then 1 else 0) := by
          rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ w) with he | he <;>
            simp [Nat.testBit_eq_decide_div_mod_eq, he]
        rw [pow_succ, Nat.mod_mul, hb]
      rw [div_mul_div_comm, ← pow_succ']
      congr 1
      rw [hx, Nat.mul_add, hadd]
      have hs : φ ((h + 2 ^ s * r) * (2 ^ w * (if x.testBit w then 1 else 0)))
            (s + (w + 1)) =
          φ ((h + 2 ^ s * r) * (if x.testBit w then 1 else 0)) (s + 1) := by
        rw [show (h + 2 ^ s * r) * (2 ^ w * (if x.testBit w then 1 else 0)) =
            2 ^ w * ((h + 2 ^ s * r) * (if x.testBit w then 1 else 0)) by ring,
          show s + (w + 1) = (s + 1) + w by omega, lift]
      rw [hs]
      cases hb : x.testBit w with
      | false => simp [stage, hzero]
      | true =>
          simp only [ite_true, Nat.mul_one]
          rw [hfirst]
          exact mul_comm _ _

/-! ## The input the remaining stages see -/

/-- after the first outcome `0`: the two halves of the input, added -/
noncomputable def foldP (z : ℂ) (w : ℕ) (φ : ℕ → ℂ) : ℕ → ℂ :=
  fun x => (φ x + z * φ (2 ^ w + x)) / (Real.sqrt 2 : ℂ)

/-- after the first outcome `1`: the two halves of the input, subtracted -/
noncomputable def foldM (z : ℂ) (w : ℕ) (φ : ℕ → ℂ) : ℕ → ℂ :=
  fun x => (φ x - z * φ (2 ^ w + x)) / (Real.sqrt 2 : ℂ)

theorem amp_even (w : ℕ) (c : ℕ → ℕ → ℂ) (r : ℕ) (φ : ℕ → ℂ) :
    ∑ x ∈ range (2 ^ (w + 1)), kern (w + 1) c (2 * r) x * φ x =
      ∑ x ∈ range (2 ^ w), kern w (shiftC c 0) r x * foldP (c 0 0) w φ x := by
  rw [sum_range_pow_succ_high]
  refine sum_congr rfl fun x hx => ?_
  rw [kern_even_lo w c r x (mem_range.mp hx), kern_even_hi w c r x (mem_range.mp hx)]
  simp only [foldP]
  ring

theorem amp_odd (w : ℕ) (c : ℕ → ℕ → ℂ) (r : ℕ) (φ : ℕ → ℂ) :
    ∑ x ∈ range (2 ^ (w + 1)), kern (w + 1) c (2 * r + 1) x * φ x =
      ∑ x ∈ range (2 ^ w), kern w (shiftC c 1) r x * foldM (c 0 0) w φ x := by
  rw [sum_range_pow_succ_high]
  refine sum_congr rfl fun x hx => ?_
  rw [kern_odd_lo w c r x (mem_range.mp hx), kern_odd_hi w c r x (mem_range.mp hx)]
  simp only [foldM]
  ring

theorem normSq_sqrt_two : normSq (Real.sqrt 2 : ℂ) = 2 := by
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

theorem normSq_half_add_sub (a b c : ℂ) (hc : normSq c = 1) :
    normSq ((a + c * b) / (Real.sqrt 2 : ℂ)) + normSq ((a - c * b) / (Real.sqrt 2 : ℂ)) =
      normSq a + normSq b := by
  rw [Complex.normSq_div, Complex.normSq_div, normSq_sqrt_two, Complex.normSq_add,
    Complex.normSq_sub, Complex.normSq_mul, hc]
  ring

/-- the two folded inputs carry the whole squared norm -/
theorem sum_normSq_fold (z : ℂ) (hz : normSq z = 1) (w : ℕ) (φ : ℕ → ℂ) :
    ∑ x ∈ range (2 ^ w), normSq (foldP z w φ x) + ∑ x ∈ range (2 ^ w), normSq (foldM z w φ x) =
      ∑ x ∈ range (2 ^ (w + 1)), normSq (φ x) := by
  rw [← sum_add_distrib, sum_range_pow_succ_high]
  exact sum_congr rfl fun x _ => normSq_half_add_sub (φ x) (φ (2 ^ w + x)) z hz

theorem normSq_foldP_sub (z z' : ℂ) (w : ℕ) (φ : ℕ → ℂ) (x : ℕ) :
    normSq (foldP z w φ x - foldP z' w φ x) = normSq (z - z') * normSq (φ (2 ^ w + x)) / 2 := by
  have h : foldP z w φ x - foldP z' w φ x = (z - z') * φ (2 ^ w + x) / (Real.sqrt 2 : ℂ) := by
    simp only [foldP]
    ring
  rw [h, Complex.normSq_div, Complex.normSq_mul, normSq_sqrt_two]

theorem normSq_foldM_sub (z z' : ℂ) (w : ℕ) (φ : ℕ → ℂ) (x : ℕ) :
    normSq (foldM z w φ x - foldM z' w φ x) = normSq (z - z') * normSq (φ (2 ^ w + x)) / 2 := by
  have h : foldM z w φ x - foldM z' w φ x =
      -((z - z') * φ (2 ^ w + x)) / (Real.sqrt 2 : ℂ) := by
    simp only [foldM]
    ring
  rw [h, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_mul, normSq_sqrt_two]

/-! ## Isometry -/

/-- a kernel on `w`-bit words that preserves the squared norm of every input -/
def IsIso (K : ℕ → ℕ → ℂ) (w : ℕ) : Prop :=
  ∀ φ : ℕ → ℂ, ∑ r ∈ range (2 ^ w), normSq (∑ x ∈ range (2 ^ w), K r x * φ x) =
    ∑ x ∈ range (2 ^ w), normSq (φ x)

/-- two kernels on `w`-bit words at operator distance at most `E` -/
def DistLe (K K' : ℕ → ℕ → ℂ) (w : ℕ) (E : ℝ) : Prop :=
  ∀ φ : ℕ → ℂ,
    ∑ r ∈ range (2 ^ w), normSq (∑ x ∈ range (2 ^ w), (K r x - K' r x) * φ x) ≤
      E ^ 2 * ∑ x ∈ range (2 ^ w), normSq (φ x)

/-- **An adaptive readout with unit phases preserves the squared norm**, whatever the phases
and however they depend on the earlier outcomes. -/
theorem kern_iso : ∀ (w : ℕ) (c : ℕ → ℕ → ℂ), (∀ u p, normSq (c u p) = 1) → IsIso (kern w c) w
  | 0, c, _ => by
      intro φ
      simp [kern]
  | w + 1, c, hc => by
      intro φ
      have h0 := kern_iso w (shiftC c 0) (fun u p => hc _ _) (foldP (c 0 0) w φ)
      have h1 := kern_iso w (shiftC c 1) (fun u p => hc _ _) (foldM (c 0 0) w φ)
      rw [sum_range_pow_succ_low]
      simp only [amp_even, amp_odd]
      rw [sum_add_distrib, h0, h1]
      exact sum_normSq_fold (c 0 0) (hc 0 0) w φ

/-! ## Distance -/

/-- one branch of the first outcome: the remaining stages on two inputs, with two kernels -/
theorem sqrt_sum_sub_le (w : ℕ) (K K' : ℕ → ℕ → ℂ) (E : ℝ) (hE : 0 ≤ E) (hK : IsIso K w)
    (hD : DistLe K K' w E) (p q : ℕ → ℂ) :
    Real.sqrt (∑ r ∈ range (2 ^ w), normSq (∑ x ∈ range (2 ^ w), K r x * p x -
        ∑ x ∈ range (2 ^ w), K' r x * q x)) ≤
      Real.sqrt (∑ x ∈ range (2 ^ w), normSq (p x - q x)) +
        E * Real.sqrt (∑ x ∈ range (2 ^ w), normSq (q x)) := by
  have hsplit : ∀ r, (∑ x ∈ range (2 ^ w), K r x * p x - ∑ x ∈ range (2 ^ w), K' r x * q x) -
      ∑ x ∈ range (2 ^ w), K r x * (p x - q x) =
        ∑ x ∈ range (2 ^ w), (K r x - K' r x) * q x := by
    intro r
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hM := sqrt_sum_normSq_le_add (range (2 ^ w))
    (fun r => ∑ x ∈ range (2 ^ w), K r x * p x - ∑ x ∈ range (2 ^ w), K' r x * q x)
    (fun r => ∑ x ∈ range (2 ^ w), K r x * (p x - q x))
  have h1 : ∑ r ∈ range (2 ^ w), normSq (∑ x ∈ range (2 ^ w), K r x * (p x - q x)) =
      ∑ x ∈ range (2 ^ w), normSq (p x - q x) := hK (fun x => p x - q x)
  have h2 : ∑ r ∈ range (2 ^ w), normSq ((∑ x ∈ range (2 ^ w), K r x * p x -
        ∑ x ∈ range (2 ^ w), K' r x * q x) - ∑ x ∈ range (2 ^ w), K r x * (p x - q x)) ≤
      E ^ 2 * ∑ x ∈ range (2 ^ w), normSq (q x) :=
    le_of_eq_of_le (sum_congr rfl fun r _ => by rw [hsplit r]) (hD q)
  have h3 : Real.sqrt (E ^ 2 * ∑ x ∈ range (2 ^ w), normSq (q x)) =
      E * Real.sqrt (∑ x ∈ range (2 ^ w), normSq (q x)) := by
    rw [Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq hE]
  have h4 := (Real.sqrt_le_sqrt h2).trans_eq h3
  have hM' : Real.sqrt (∑ r ∈ range (2 ^ w), normSq (∑ x ∈ range (2 ^ w), K r x * p x -
        ∑ x ∈ range (2 ^ w), K' r x * q x)) ≤
      Real.sqrt (∑ r ∈ range (2 ^ w), normSq (∑ x ∈ range (2 ^ w), K r x * (p x - q x))) +
        Real.sqrt (∑ r ∈ range (2 ^ w), normSq ((∑ x ∈ range (2 ^ w), K r x * p x -
          ∑ x ∈ range (2 ^ w), K' r x * q x) - ∑ x ∈ range (2 ^ w), K r x * (p x - q x))) := hM
  rw [h1] at hM'
  linarith

/-- the triangle inequality of the plane, on two pairs with bounded squared lengths -/
theorem two_minkowski (a0 a1 e0 e1 p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : a0 ^ 2 + a1 ^ 2 ≤ p ^ 2) (he : e0 ^ 2 + e1 ^ 2 ≤ q ^ 2) :
    (a0 + e0) ^ 2 + (a1 + e1) ^ 2 ≤ (p + q) ^ 2 := by
  have hcs : (a0 * e0 + a1 * e1) ^ 2 ≤ (a0 ^ 2 + a1 ^ 2) * (e0 ^ 2 + e1 ^ 2) := by
    nlinarith [sq_nonneg (a0 * e1 - a1 * e0)]
  have hpq : (a0 ^ 2 + a1 ^ 2) * (e0 ^ 2 + e1 ^ 2) ≤ (p * q) ^ 2 := by
    have h := mul_le_mul ha he (by positivity) (by positivity)
    calc (a0 ^ 2 + a1 ^ 2) * (e0 ^ 2 + e1 ^ 2) ≤ p ^ 2 * q ^ 2 := h
      _ = (p * q) ^ 2 := by ring
  have hx : a0 * e0 + a1 * e1 ≤ p * q := by
    by_contra h
    have h' := not_le.mp h
    have hpos : 0 ≤ p * q := mul_nonneg hp hq
    nlinarith [mul_pos (sub_pos.mpr h') (by linarith : 0 < a0 * e0 + a1 * e1 + p * q)]
  nlinarith [ha, he, hx]

/-- **Two adaptive readouts whose stage phases differ by at most `ε u` are at operator
distance at most `Σ_u ε u`.** The bound on stage `u` is uniform in the earlier outcomes. -/
theorem kern_dist : ∀ (w : ℕ) (c c' : ℕ → ℕ → ℂ) (ε : ℕ → ℝ),
    (∀ u p, normSq (c u p) = 1) → (∀ u p, normSq (c' u p) = 1) → (∀ u, 0 ≤ ε u) →
    (∀ u p, normSq (c u p - c' u p) ≤ ε u ^ 2) →
    DistLe (kern w c) (kern w c') w (∑ u ∈ range w, ε u)
  | 0, c, c', ε, _, _, _, _ => by
      intro φ
      simp [kern]
  | w + 1, c, c', ε, hc, hc', hε0, hε => by
      intro φ
      have hE0 : 0 ≤ ∑ u ∈ range w, ε (u + 1) := sum_nonneg fun u _ => hε0 _
      have hΦ0 : 0 ≤ ∑ x ∈ range (2 ^ (w + 1)), normSq (φ x) :=
        sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have iso0 := kern_iso w (shiftC c 0) (fun u p => hc _ _)
      have iso1 := kern_iso w (shiftC c 1) (fun u p => hc _ _)
      have d0 := kern_dist w (shiftC c 0) (shiftC c' 0) (fun u => ε (u + 1))
        (fun u p => hc _ _) (fun u p => hc' _ _) (fun u => hε0 _) (fun u p => hε _ _)
      have d1 := kern_dist w (shiftC c 1) (shiftC c' 1) (fun u => ε (u + 1))
        (fun u p => hc _ _) (fun u p => hc' _ _) (fun u => hε0 _) (fun u p => hε _ _)
      have b0 := sqrt_sum_sub_le w _ _ _ hE0 iso0 d0 (foldP (c 0 0) w φ) (foldP (c' 0 0) w φ)
      have b1 := sqrt_sum_sub_le w _ _ _ hE0 iso1 d1 (foldM (c 0 0) w φ) (foldM (c' 0 0) w φ)
      -- the left side, by the first outcome
      have hL : ∑ r ∈ range (2 ^ (w + 1)), normSq (∑ x ∈ range (2 ^ (w + 1)),
            (kern (w + 1) c r x - kern (w + 1) c' r x) * φ x) =
          ∑ r ∈ range (2 ^ w), normSq (∑ x ∈ range (2 ^ w),
              kern w (shiftC c 0) r x * foldP (c 0 0) w φ x -
            ∑ x ∈ range (2 ^ w), kern w (shiftC c' 0) r x * foldP (c' 0 0) w φ x) +
          ∑ r ∈ range (2 ^ w), normSq (∑ x ∈ range (2 ^ w),
              kern w (shiftC c 1) r x * foldM (c 0 0) w φ x -
            ∑ x ∈ range (2 ^ w), kern w (shiftC c' 1) r x * foldM (c' 0 0) w φ x) := by
        rw [sum_range_pow_succ_low, sum_add_distrib]
        congr 1 <;> refine sum_congr rfl fun r _ => ?_
        · rw [← amp_even w c r φ, ← amp_even w c' r φ, ← sum_sub_distrib]
          exact congrArg normSq (sum_congr rfl fun x _ => by ring)
        · rw [← amp_odd w c r φ, ← amp_odd w c' r φ, ← sum_sub_distrib]
          exact congrArg normSq (sum_congr rfl fun x _ => by ring)
      -- the first stage's own difference
      have hA : ∑ x ∈ range (2 ^ w), normSq (foldP (c 0 0) w φ x - foldP (c' 0 0) w φ x) +
          ∑ x ∈ range (2 ^ w), normSq (foldM (c 0 0) w φ x - foldM (c' 0 0) w φ x) ≤
            ε 0 ^ 2 * ∑ x ∈ range (2 ^ (w + 1)), normSq (φ x) := by
        have hsum : ∑ x ∈ range (2 ^ w), normSq (foldP (c 0 0) w φ x - foldP (c' 0 0) w φ x) +
            ∑ x ∈ range (2 ^ w), normSq (foldM (c 0 0) w φ x - foldM (c' 0 0) w φ x) =
              normSq (c 0 0 - c' 0 0) * ∑ x ∈ range (2 ^ w), normSq (φ (2 ^ w + x)) := by
          simp only [normSq_foldP_sub, normSq_foldM_sub]
          rw [← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun x _ => by ring
        have hhi : ∑ x ∈ range (2 ^ w), normSq (φ (2 ^ w + x)) ≤
            ∑ x ∈ range (2 ^ (w + 1)), normSq (φ x) := by
          rw [sum_range_pow_succ_high, sum_add_distrib]
          exact le_add_of_nonneg_left (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        rw [hsum]
        exact mul_le_mul (hε 0 0) hhi (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
          (sq_nonneg _)
      have hΨ := sum_normSq_fold (c' 0 0) (hc' 0 0) w φ
      have nn : ∀ f : ℕ → ℂ, 0 ≤ ∑ x ∈ range (2 ^ w), normSq (f x) :=
        fun f => sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have key := two_minkowski
        (Real.sqrt (∑ x ∈ range (2 ^ w), normSq (foldP (c 0 0) w φ x - foldP (c' 0 0) w φ x)))
        (Real.sqrt (∑ x ∈ range (2 ^ w), normSq (foldM (c 0 0) w φ x - foldM (c' 0 0) w φ x)))
        ((∑ u ∈ range w, ε (u + 1)) *
          Real.sqrt (∑ x ∈ range (2 ^ w), normSq (foldP (c' 0 0) w φ x)))
        ((∑ u ∈ range w, ε (u + 1)) *
          Real.sqrt (∑ x ∈ range (2 ^ w), normSq (foldM (c' 0 0) w φ x)))
        (ε 0 * Real.sqrt (∑ x ∈ range (2 ^ (w + 1)), normSq (φ x)))
        ((∑ u ∈ range w, ε (u + 1)) * Real.sqrt (∑ x ∈ range (2 ^ (w + 1)), normSq (φ x)))
        (mul_nonneg (hε0 0) (Real.sqrt_nonneg _)) (mul_nonneg hE0 (Real.sqrt_nonneg _))
        (by
          rw [Real.sq_sqrt (nn _), Real.sq_sqrt (nn _), mul_pow, Real.sq_sqrt hΦ0]
          exact hA)
        (by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (nn _), Real.sq_sqrt (nn _),
            Real.sq_sqrt hΦ0, ← mul_add, hΨ])
      rw [hL, sum_range_succ']
      have hT0 : 0 ≤ ∑ r ∈ range (2 ^ w), normSq (∑ x ∈ range (2 ^ w),
              kern w (shiftC c 0) r x * foldP (c 0 0) w φ x -
            ∑ x ∈ range (2 ^ w), kern w (shiftC c' 0) r x * foldP (c' 0 0) w φ x) :=
        sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have hT1 : 0 ≤ ∑ r ∈ range (2 ^ w), normSq (∑ x ∈ range (2 ^ w),
              kern w (shiftC c 1) r x * foldM (c 0 0) w φ x -
            ∑ x ∈ range (2 ^ w), kern w (shiftC c' 1) r x * foldM (c' 0 0) w φ x) :=
        sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have s0 := pow_le_pow_left₀ (Real.sqrt_nonneg _) b0 2
      have s1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) b1 2
      rw [Real.sq_sqrt hT0] at s0
      rw [Real.sq_sqrt hT1] at s1
      have hfin : (ε 0 * Real.sqrt (∑ x ∈ range (2 ^ (w + 1)), normSq (φ x)) +
          (∑ u ∈ range w, ε (u + 1)) *
            Real.sqrt (∑ x ∈ range (2 ^ (w + 1)), normSq (φ x))) ^ 2 =
          (∑ u ∈ range w, ε (u + 1) + ε 0) ^ 2 *
            ∑ x ∈ range (2 ^ (w + 1)), normSq (φ x) := by
        rw [← add_mul, mul_pow, Real.sq_sqrt hΦ0]
        ring
      linarith

/-! ## Two readouts in sequence -/

/-- **Two readouts on two data words.** If the first pair of kernels is at distance `E1`, the
second at `E2`, and the kernels kept in the two halves of the telescope preserve the norm, the
pairs of readouts are at distance `E1 + E2`. -/
theorem two_register (w1 w2 : ℕ) (K1 K1' K2 K2' : ℕ → ℕ → ℂ) (E1 E2 : ℝ) (hE1 : 0 ≤ E1)
    (hE2 : 0 ≤ E2) (i1 : IsIso K1' w1) (i2 : IsIso K2 w2) (d1 : DistLe K1 K1' w1 E1)
    (d2 : DistLe K2 K2' w2 E2) (ψ : ℕ → ℕ → ℂ) :
    ∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2),
        normSq (∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2),
          (K1 r1 x1 * K2 r2 x2 - K1' r1 x1 * K2' r2 x2) * ψ x1 x2) ≤
      (E1 + E2) ^ 2 * ∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2), normSq (ψ x1 x2) := by
  set Ψ : ℝ := ∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2), normSq (ψ x1 x2) with hΨ
  have hΨ0 : 0 ≤ Ψ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  let U : ℕ → ℕ → ℂ := fun r1 r2 => ∑ x2 ∈ range (2 ^ w2),
    K2 r2 x2 * ∑ x1 ∈ range (2 ^ w1), (K1 r1 x1 - K1' r1 x1) * ψ x1 x2
  let V : ℕ → ℕ → ℂ := fun r1 r2 => ∑ x2 ∈ range (2 ^ w2),
    (K2 r2 x2 - K2' r2 x2) * ∑ x1 ∈ range (2 ^ w1), K1' r1 x1 * ψ x1 x2
  have hUV : ∀ r1 r2, ∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2),
      (K1 r1 x1 * K2 r2 x2 - K1' r1 x1 * K2' r2 x2) * ψ x1 x2 = U r1 r2 + V r1 r2 := by
    intro r1 r2
    show _ = (∑ x2 ∈ range (2 ^ w2),
        K2 r2 x2 * ∑ x1 ∈ range (2 ^ w1), (K1 r1 x1 - K1' r1 x1) * ψ x1 x2) +
      ∑ x2 ∈ range (2 ^ w2),
        (K2 r2 x2 - K2' r2 x2) * ∑ x1 ∈ range (2 ^ w1), K1' r1 x1 * ψ x1 x2
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun x2 _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x1 _ => by ring
  -- the first half: the second readout kept, the first one moved
  have hU : ∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2), normSq (U r1 r2) ≤ E1 ^ 2 * Ψ := by
    have h1 : ∀ r1, ∑ r2 ∈ range (2 ^ w2), normSq (U r1 r2) =
        ∑ x2 ∈ range (2 ^ w2),
          normSq (∑ x1 ∈ range (2 ^ w1), (K1 r1 x1 - K1' r1 x1) * ψ x1 x2) :=
      fun r1 => i2 (fun x2 => ∑ x1 ∈ range (2 ^ w1), (K1 r1 x1 - K1' r1 x1) * ψ x1 x2)
    calc ∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2), normSq (U r1 r2)
        = ∑ r1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2),
            normSq (∑ x1 ∈ range (2 ^ w1), (K1 r1 x1 - K1' r1 x1) * ψ x1 x2) :=
          sum_congr rfl fun r1 _ => h1 r1
      _ = ∑ x2 ∈ range (2 ^ w2), ∑ r1 ∈ range (2 ^ w1),
            normSq (∑ x1 ∈ range (2 ^ w1), (K1 r1 x1 - K1' r1 x1) * ψ x1 x2) := sum_comm
      _ ≤ ∑ x2 ∈ range (2 ^ w2), E1 ^ 2 * ∑ x1 ∈ range (2 ^ w1), normSq (ψ x1 x2) :=
          sum_le_sum fun x2 _ => d1 (fun x1 => ψ x1 x2)
      _ = E1 ^ 2 * Ψ := by rw [← mul_sum, hΨ, sum_comm]
  -- the second half: the first readout fixed, the second one moved
  have hV : ∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2), normSq (V r1 r2) ≤ E2 ^ 2 * Ψ := by
    have h1 : ∀ r1, ∑ r2 ∈ range (2 ^ w2), normSq (V r1 r2) ≤
        E2 ^ 2 * ∑ x2 ∈ range (2 ^ w2),
          normSq (∑ x1 ∈ range (2 ^ w1), K1' r1 x1 * ψ x1 x2) :=
      fun r1 => d2 (fun x2 => ∑ x1 ∈ range (2 ^ w1), K1' r1 x1 * ψ x1 x2)
    calc ∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2), normSq (V r1 r2)
        ≤ ∑ r1 ∈ range (2 ^ w1), E2 ^ 2 * ∑ x2 ∈ range (2 ^ w2),
            normSq (∑ x1 ∈ range (2 ^ w1), K1' r1 x1 * ψ x1 x2) :=
          sum_le_sum fun r1 _ => h1 r1
      _ = E2 ^ 2 * ∑ x2 ∈ range (2 ^ w2), ∑ r1 ∈ range (2 ^ w1),
            normSq (∑ x1 ∈ range (2 ^ w1), K1' r1 x1 * ψ x1 x2) := by
          rw [← mul_sum, sum_comm]
      _ = E2 ^ 2 * ∑ x2 ∈ range (2 ^ w2), ∑ x1 ∈ range (2 ^ w1), normSq (ψ x1 x2) := by
          rw [sum_congr rfl fun x2 _ => i1 (fun x1 => ψ x1 x2)]
      _ = E2 ^ 2 * Ψ := by rw [hΨ, sum_comm]
  -- the triangle inequality over the pairs of outcomes
  have hM := sqrt_sum_normSq_le_add (range (2 ^ w1) ×ˢ range (2 ^ w2))
    (fun p : ℕ × ℕ => U p.1 p.2 + V p.1 p.2) (fun p : ℕ × ℕ => U p.1 p.2)
  have e1 : ∑ p ∈ range (2 ^ w1) ×ˢ range (2 ^ w2), normSq (U p.1 p.2 + V p.1 p.2) =
      ∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2),
        normSq (∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2),
          (K1 r1 x1 * K2 r2 x2 - K1' r1 x1 * K2' r2 x2) * ψ x1 x2) := by
    rw [sum_product]
    exact sum_congr rfl fun r1 _ => sum_congr rfl fun r2 _ => by rw [hUV r1 r2]
  have e2 : ∑ p ∈ range (2 ^ w1) ×ˢ range (2 ^ w2), normSq (U p.1 p.2) =
      ∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2), normSq (U r1 r2) := sum_product _ _ _
  have e3 : ∑ p ∈ range (2 ^ w1) ×ˢ range (2 ^ w2),
      normSq (U p.1 p.2 + V p.1 p.2 - U p.1 p.2) =
        ∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2), normSq (V r1 r2) := by
    rw [sum_product]
    exact sum_congr rfl fun r1 _ => sum_congr rfl fun r2 _ => by rw [add_sub_cancel_left]
  have hM' : Real.sqrt (∑ p ∈ range (2 ^ w1) ×ˢ range (2 ^ w2),
        normSq (U p.1 p.2 + V p.1 p.2)) ≤
      Real.sqrt (∑ p ∈ range (2 ^ w1) ×ˢ range (2 ^ w2), normSq (U p.1 p.2)) +
        Real.sqrt (∑ p ∈ range (2 ^ w1) ×ˢ range (2 ^ w2),
          normSq (U p.1 p.2 + V p.1 p.2 - U p.1 p.2)) := hM
  rw [e1, e2, e3] at hM'
  have sU : Real.sqrt (∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2), normSq (U r1 r2)) ≤
      E1 * Real.sqrt Ψ := by
    refine (Real.sqrt_le_sqrt hU).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg E1), Real.sqrt_sq hE1]
  have sV : Real.sqrt (∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2), normSq (V r1 r2)) ≤
      E2 * Real.sqrt Ψ := by
    refine (Real.sqrt_le_sqrt hV).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg E2), Real.sqrt_sq hE2]
  have hle : Real.sqrt (∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2),
      normSq (∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2),
        (K1 r1 x1 * K2 r2 x2 - K1' r1 x1 * K2' r2 x2) * ψ x1 x2)) ≤
      (E1 + E2) * Real.sqrt Ψ := by linarith
  have h := (Real.sqrt_le_iff.mp hle).2
  rwa [mul_pow, Real.sq_sqrt hΨ0] at h

/-! ## Phases close in angle; the exact Fourier kernel -/

theorem sqrt_two_pow_cast (w : ℕ) : (Real.sqrt ((2 : ℝ) ^ w) : ℂ) = (Real.sqrt 2 : ℂ) ^ w := by
  have h : (Real.sqrt 2 ^ w) ^ 2 = (2 : ℝ) ^ w := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [← h, Real.sqrt_sq (by positivity), Complex.ofReal_pow]

/-- two phases differ by at most the difference of their angles -/
theorem normSq_exp_sub_exp_le (α β : ℝ) :
    normSq (Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))) ≤
      (β - α) ^ 2 := by
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      -(Complex.exp (Complex.I * (α : ℂ)) *
        (Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) - 1)) := by
    rw [mul_sub, ← Complex.exp_add, mul_one, Complex.ofReal_sub,
      show Complex.I * (α : ℂ) + Complex.I * ((β : ℂ) - (α : ℂ)) = Complex.I * (β : ℂ) by ring]
    ring
  have hn1 : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal α
  have hle : ‖Complex.exp (Complex.I * ((β - α : ℝ) : ℂ)) - 1‖ ≤ |β - α| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := β - α)
    rwa [Real.norm_eq_abs] at h
  rw [hfac, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hn1, one_pow, one_mul, ← sq_abs (β - α)]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- the tail of the halving series from `g` on is at most `(1/2)^g` -/
theorem geom_tail (g : ℕ) :
    ∀ k, ∑ d ∈ Ico g (g + k), (1 / 2 : ℝ) ^ (d + 1) = (1 / 2) ^ g - (1 / 2) ^ (g + k)
  | 0 => by simp
  | k + 1 => by
      rw [← add_assoc, sum_Ico_succ_top (by omega), geom_tail g k]
      ring

/-- the exact Fourier kernel on `w` bits: outcome `r`, data word `x` -/
noncomputable def fourierK (w r x : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x % 2 ^ w * r : ℕ) : ℂ) / (2 : ℂ) ^ w) /
    (Real.sqrt ((2 : ℝ) ^ w) : ℂ)

/-! ## Masses by classes -/

/-- The squared norms of the class sums of a family, summed over the classes, are a Gram sum over
the pairs of members in one class. -/
theorem sum_normSq_classes {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (I : Finset κ)
    (key : ι → κ) (α : ι → ℂ) (hkey : ∀ x ∈ S, key x ∈ I) :
    ∑ i ∈ I, normSq (∑ x ∈ S, if key x = i then α x else 0) =
      ∑ x ∈ S, ∑ x' ∈ S, if key x = key x' then (α x * (starRingEnd ℂ) (α x')).re else 0 := by
  have h1 : ∀ i, normSq (∑ x ∈ S, if key x = i then α x else 0) =
      ∑ x ∈ S, ∑ x' ∈ S,
        if key x = i ∧ key x' = i then (α x * (starRingEnd ℂ) (α x')).re else 0 := by
    intro i
    have hz : ∀ z : ℂ, normSq z = (z * (starRingEnd ℂ) z).re := by
      intro z
      rw [Complex.mul_conj]
      exact (Complex.ofReal_re _).symm
    rw [hz, map_sum, sum_mul_sum, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun x' _ => ?_
    by_cases hx : key x = i <;> by_cases hx' : key x' = i <;> simp [hx, hx']
  rw [sum_congr rfl fun i _ => h1 i, sum_comm (s := I) (t := S)]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm (s := I) (t := S)]
  refine sum_congr rfl fun x' _ => ?_
  rw [sum_eq_single (key x)]
  · by_cases h : key x = key x'
    · rw [ite_eq_left ⟨rfl, h.symm⟩, ite_eq_left h]
    · rw [ite_eq_right (fun hh => h hh.2.symm), ite_eq_right h]
  · intro i _ hi
    rw [ite_eq_right (fun hh => hi hh.1.symm)]
  · intro hni
    exact absurd (hkey x hx) hni

/-- a sum with at most one nonzero term: its squared norm is the sum of the squared norms -/
theorem normSq_sum_ite_of_unique {ι : Type*} (A : Finset ι) (P : ι → Prop) [DecidablePred P]
    (c : ℂ) (huniq : ∀ s ∈ A, ∀ s' ∈ A, P s → P s' → s = s') :
    normSq (∑ s ∈ A, if P s then c else 0) = ∑ s ∈ A, if P s then normSq c else 0 := by
  by_cases h : ∃ s ∈ A, P s
  · obtain ⟨s0, hs0, hP⟩ := h
    have e1 : (∑ s ∈ A, if P s then c else 0) = c :=
      (sum_eq_single_of_mem s0 hs0 fun s hs hne =>
        ite_eq_right fun hPs => hne (huniq s hs s0 hs0 hPs hP)).trans (ite_eq_left hP)
    have e2 : (∑ s ∈ A, if P s then normSq c else 0) = normSq c :=
      (sum_eq_single_of_mem s0 hs0 fun s hs hne =>
        ite_eq_right fun hPs => hne (huniq s hs s0 hs0 hPs hP)).trans (ite_eq_left hP)
    rw [e1, e2]
  · have h0 : ∀ s ∈ A, ¬ P s := fun s hs hPs => h ⟨s, hs, hPs⟩
    rw [sum_eq_zero fun s hs => ite_eq_right (h0 s hs), sum_eq_zero fun s hs => ite_eq_right (h0 s hs),
      map_zero]

/-- The amplitude of the readings `p.1 = r1 + 2^w1 · r2` on the class `p.2`, for two readouts `K1`,
`K2` in sequence on the two data words of the class inputs `ψ`. -/
noncomputable def classAmp (w1 w2 : ℕ) (K1 K2 : ℕ → ℕ → ℂ) (ψ : ℕ → ℕ → ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  ∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2),
    K1 (p.1 % 2 ^ w1) x1 * K2 (p.1 / 2 ^ w1) x2 * ψ p.2 x1 x2

theorem classAmp_sub (w1 w2 : ℕ) (K1 K1' K2 K2' : ℕ → ℕ → ℂ) (ψ : ℕ → ℕ → ℕ → ℂ)
    (r1 r2 e0 : ℕ) (hr1 : r1 < 2 ^ w1) :
    classAmp w1 w2 K1 K2 ψ (r1 + 2 ^ w1 * r2, e0) -
        classAmp w1 w2 K1' K2' ψ (r1 + 2 ^ w1 * r2, e0) =
      ∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2),
        (K1 r1 x1 * K2 r2 x2 - K1' r1 x1 * K2' r2 x2) * ψ e0 x1 x2 := by
  have hm : (r1 + 2 ^ w1 * r2) % 2 ^ w1 = r1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
  have hdv : (r1 + 2 ^ w1 * r2) / 2 ^ w1 = r2 := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hr1, zero_add]
  unfold classAmp
  simp only [hm, hdv]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x1 _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x2 _ => ?_
  ring

/-- **Two pairs of readouts at a bounded operator distance give close event masses.** The
readings are the words `M = r1 + 2^w1 · r2`; the event is any set of readings; the masses are summed
over `T` classes whose inputs `ψ` have total squared norm at most `1`. -/
theorem sqrt_classMass_sub_le (w1 w2 T : ℕ) (K1 K1' K2 K2' : ℕ → ℕ → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hd : ∀ ψ : ℕ → ℕ → ℂ,
      ∑ r1 ∈ range (2 ^ w1), ∑ r2 ∈ range (2 ^ w2),
          normSq (∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2),
            (K1 r1 x1 * K2 r2 x2 - K1' r1 x1 * K2' r2 x2) * ψ x1 x2) ≤
        E ^ 2 * ∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2), normSq (ψ x1 x2))
    (ψ : ℕ → ℕ → ℕ → ℂ)
    (hψ : ∑ e0 ∈ range T, ∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2),
      normSq (ψ e0 x1 x2) ≤ 1)
    (good : ℕ → Prop) [DecidablePred good] :
    Real.sqrt (∑ M ∈ range (2 ^ w1 * 2 ^ w2), if good M then
        ∑ e0 ∈ range T, normSq (classAmp w1 w2 K1' K2' ψ (M, e0)) else 0) - E ≤
      Real.sqrt (∑ M ∈ range (2 ^ w1 * 2 ^ w2), if good M then
        ∑ e0 ∈ range T, normSq (classAmp w1 w2 K1 K2 ψ (M, e0)) else 0) := by
  have hev : ∀ F : ℕ × ℕ → ℂ,
      (∑ M ∈ range (2 ^ w1 * 2 ^ w2), if good M then
        ∑ e0 ∈ range T, normSq (F (M, e0)) else 0) =
        ∑ p ∈ (range (2 ^ w1 * 2 ^ w2)).filter good ×ˢ range T, normSq (F p) := by
    intro F
    rw [sum_product, sum_filter]
  have key := sqrt_event_sub_le ((range (2 ^ w1 * 2 ^ w2)).filter good ×ˢ range T)
    (range (2 ^ w1 * 2 ^ w2) ×ˢ range T)
    (product_subset_product (filter_subset _ _) (Subset.refl _))
    (classAmp w1 w2 K1 K2 ψ) (classAmp w1 w2 K1' K2' ψ)
  have hall : ∑ p ∈ range (2 ^ w1 * 2 ^ w2) ×ˢ range T,
      normSq (classAmp w1 w2 K1 K2 ψ p - classAmp w1 w2 K1' K2' ψ p) ≤ E ^ 2 := by
    rw [sum_product, sum_comm (s := range (2 ^ w1 * 2 ^ w2)) (t := range T)]
    calc ∑ e0 ∈ range T, ∑ M ∈ range (2 ^ w1 * 2 ^ w2),
            normSq (classAmp w1 w2 K1 K2 ψ (M, e0) - classAmp w1 w2 K1' K2' ψ (M, e0))
        ≤ ∑ e0 ∈ range T, E ^ 2 *
            ∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2), normSq (ψ e0 x1 x2) := by
          refine sum_le_sum fun e0 _ => ?_
          rw [sum_range_mul_split (2 ^ w1) (fun M => normSq (classAmp w1 w2 K1 K2 ψ (M, e0) -
            classAmp w1 w2 K1' K2' ψ (M, e0))) (2 ^ w2),
            sum_comm (s := range (2 ^ w2)) (t := range (2 ^ w1))]
          refine le_of_eq_of_le ?_ (hd (ψ e0))
          refine sum_congr rfl fun r1 hr1 => sum_congr rfl fun r2 _ => ?_
          show normSq (classAmp w1 w2 K1 K2 ψ (r1 + 2 ^ w1 * r2, e0) -
            classAmp w1 w2 K1' K2' ψ (r1 + 2 ^ w1 * r2, e0)) = _
          rw [classAmp_sub w1 w2 K1 K1' K2 K2' ψ r1 r2 e0 (mem_range.mp hr1)]
      _ = E ^ 2 * ∑ e0 ∈ range T,
            ∑ x1 ∈ range (2 ^ w1), ∑ x2 ∈ range (2 ^ w2), normSq (ψ e0 x1 x2) :=
          (mul_sum _ _ _).symm
      _ ≤ E ^ 2 * 1 := mul_le_mul_of_nonneg_left hψ (sq_nonneg E)
      _ = E ^ 2 := mul_one _
  have hsq : Real.sqrt (∑ p ∈ range (2 ^ w1 * 2 ^ w2) ×ˢ range T,
      normSq (classAmp w1 w2 K1 K2 ψ p - classAmp w1 w2 K1' K2' ψ p)) ≤ E :=
    (Real.sqrt_le_sqrt hall).trans (le_of_eq (Real.sqrt_sq hE))
  rw [hev (classAmp w1 w2 K1' K2' ψ), hev (classAmp w1 w2 K1 K2 ψ)]
  linarith

#verify_clean stage_star
#verify_clean kern_eq_prod
#verify_clean kern_star
#verify_clean kern_phase_character
#verify_clean kern_iso
#verify_clean kern_dist
#verify_clean two_register
#verify_clean normSq_exp_sub_exp_le
#verify_clean sum_normSq_classes
#verify_clean sqrt_classMass_sub_le

end FormalRV.QParamSpec.BasisAdaptiveReadout
