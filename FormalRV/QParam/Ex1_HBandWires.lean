/-
  FormalRV.QParam.Ex1_HBandWires — ★★★★★★ **A BAND OF HADAMARDS, OVER AN ARBITRARY WIRE FAMILY.**

  ⚠⚠ **`Ex1_ParallelH`'s §4 IS THIS DEVELOPMENT AT `wire i = base + i`, AND NOTHING ELSE.**  Its
  `bandAssign` reads the band's membership test as `base ≤ j ∧ j < base + n` and recovers the bit
  index as `j - base`; both are the CONTIGUOUS family showing through, and neither is what the
  linear algebra needs.  What the induction actually uses is that the `n` wires are DISTINCT — the
  Hadamard sign is `+1` only because the wire being opened was untouched by the earlier trips.

  ★ SO THE FAMILY IS A PARAMETER HERE and the contiguous band is derived from it
  (`Ex1_ParallelH` §4a).  `70_Gidney2025.prog` lays its registers out at STRIDE THREE
  (`q[accBase+1, accBase + 3*maskBits + 1 : 3)`), so its `scatterBand` is a band of Hadamards on
  `wire b = accBase + 3*b + 1` — reachable from here, and unreachable from a `base + i` rail.

  ⚠ THE ASSIGNMENT IS DEFINED BY RECURSION, NOT BY A MEMBERSHIP TEST.  `fun j => if ∃ i < n,
  j = wire i then testBit x (that i) else false` would need to INVERT the family; peeling one wire
  at a time needs nothing but the family itself, and it is the shape the induction below wants.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Core.DensitySem
import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.Ex1W

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_embedU)

/-! ## §1 THE ASSIGNMENT -/

/-- writes the low `n` bits of `x` onto `wire 0 … wire (n-1)`, everything else `false`.

⚠ `x` is an INDEX, not "the integer in the band": bit `i` lands on `wire i`.  §3's injectivity is
what makes the `2^n`-term sum below a sum over `2^n` DISTINCT basis states. -/
def bandAssignW (wire : Nat → Nat) : Nat → Nat → (Nat → Bool)
  | 0,     _ => fun _ => false
  | n + 1, x => update (bandAssignW wire n x) (wire n) (Nat.testBit x n)

theorem bandAssignW_zero (wire : Nat → Nat) (x : Nat) :
    bandAssignW wire 0 x = (fun _ => false) := rfl

theorem bandAssignW_succ (wire : Nat → Nat) (n x : Nat) :
    bandAssignW wire (n + 1) x
      = update (bandAssignW wire n x) (wire n) (Nat.testBit x n) := rfl

/-- ★ **THE FRAME.**  A wire the family does not name below `n` is untouched. -/
theorem bandAssignW_off (wire : Nat → Nat) (x : Nat) :
    ∀ n (w : Nat), (∀ i, i < n → w ≠ wire i) → bandAssignW wire n x w = false := by
  intro n
  induction n with
  | zero => intro w _; rfl
  | succ k ih =>
      intro w hw
      rw [bandAssignW_succ, update_neq _ _ _ _ (hw k (by omega))]
      exact ih w (fun i hi => hw i (by omega))

/-- ★★★★★ **THE VALUE ON THE BAND** — and INJECTIVITY is the only thing it needs from the family.
Without it the `i`-th wire could be reopened by a later trip and would not read back `x`'s bit. -/
theorem bandAssignW_at (wire : Nat → Nat) (x : Nat) :
    ∀ n i, i < n → (∀ a b, a < n → b < n → wire a = wire b → a = b) →
      bandAssignW wire n x (wire i) = Nat.testBit x i := by
  intro n
  induction n with
  | zero => intro i hi _; omega
  | succ k ih =>
      intro i hi hinj
      rw [bandAssignW_succ]
      by_cases hik : i = k
      · subst hik; rw [update_eq]
      · rw [update_neq _ _ _ _ (fun h => hik (hinj i k (by omega) (by omega) h))]
        exact ih i (by omega) (fun a b ha hb h => hinj a b (by omega) (by omega) h)

/-- the wire about to be opened is still `false` — this is what makes the Hadamard sign `+1`. -/
theorem bandAssignW_at_top (wire : Nat → Nat) (x n : Nat)
    (hne : ∀ i, i < n → wire n ≠ wire i) :
    bandAssignW wire n x (wire n) = false :=
  bandAssignW_off wire x n (wire n) hne

/-- only the low `n` bits of the index are read. -/
theorem bandAssignW_congr (wire : Nat → Nat) :
    ∀ n (x y : Nat), (∀ i, i < n → Nat.testBit x i = Nat.testBit y i) →
      bandAssignW wire n x = bandAssignW wire n y := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
      intro x y h
      rw [bandAssignW_succ, bandAssignW_succ, h k (by omega),
        ih x y (fun i hi => h i (by omega))]

theorem bandAssignW_snoc_false (wire : Nat → Nat) (n x : Nat) (hx : x < 2 ^ n) :
    update (bandAssignW wire n x) (wire n) false = bandAssignW wire (n + 1) x := by
  rw [bandAssignW_succ, Nat.testBit_lt_two_pow hx]

theorem bandAssignW_snoc_true (wire : Nat → Nat) (n x : Nat) (hx : x < 2 ^ n) :
    update (bandAssignW wire n x) (wire n) true = bandAssignW wire (n + 1) (2 ^ n + x) := by
  have hlow : bandAssignW wire n (2 ^ n + x) = bandAssignW wire n x :=
    bandAssignW_congr wire n _ _ (fun i hi => by
      rw [Nat.testBit_two_pow_add_gt hi])
  have htop : Nat.testBit (2 ^ n + x) n = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]; rfl
  rw [bandAssignW_succ, hlow, htop]

/-! ## §2 THE BAND'S UNITARY, AND WHAT IT DOES TO |0…0⟩ -/

/-- ⚠ `uc_eval (H q)` is `pad_u … hMatrix`, but only after `rotation_H`.  `Ex1_ParallelH` has the
same one-line bridge under the name `uc_eval_H_eq_pad`; that file is now DOWNSTREAM of this one, so
the bridge is stated here and re-exported there rather than copied. -/
theorem uc_eval_H_eq_padW (dim q : Nat) :
    uc_eval (BaseUCom.H q : BaseUCom dim) = pad_u dim q hMatrix := by
  show pad_u dim q (rotation (Real.pi / 2) 0 Real.pi) = _
  rw [rotation_H]

/-- ⚠ `bandMatW … 0 = 1` UNCONDITIONALLY, matching `Com.cskip` — the same reason
`Ex1_ParallelH.bandMat` is defined recursively rather than as `uc_eval (npar …)` (its defect D5). -/
noncomputable def bandMatW (dim : Nat) (wire : Nat → Nat) : Nat → Square dim
  | 0     => 1
  | k + 1 => pad_u dim (wire k) hMatrix * bandMatW dim wire k

theorem bandMatW_zero (dim : Nat) (wire : Nat → Nat) : bandMatW dim wire 0 = 1 := rfl

theorem bandMatW_succ (dim : Nat) (wire : Nat → Nat) (k : Nat) :
    bandMatW dim wire (k + 1) = pad_u dim (wire k) hMatrix * bandMatW dim wire k := rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`H^{⊗n}|0…0⟩` OVER AN ARBITRARY DISTINCT-WIRE FAMILY.**  One induction, and the two
hypotheses are exactly what it consumes: every wire is IN RANGE (so `f_to_vec_H_proved` applies)
and the wires are DISTINCT (so the one being opened is still `false`). -/
theorem bandMatW_on_zeros (dim : Nat) (wire : Nat → Nat) :
    ∀ n, (∀ i, i < n → wire i < dim) →
      (∀ a b, a < n → b < n → wire a = wire b → a = b) →
      bandMatW dim wire n * f_to_vec dim (fun _ => false)
        = ((Real.sqrt 2 / 2 : ℂ)) ^ n •
            ∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssignW wire n x) := by
  intro n
  induction n with
  | zero =>
      intro _ _
      rw [bandMatW_zero, Matrix.one_mul, pow_zero, one_smul, pow_zero, Finset.sum_range_one]
      rfl
  | succ n ih =>
      intro hfit hinj
      have hlt : wire n < dim := hfit n (by omega)
      have ihn := ih (fun i hi => hfit i (by omega))
        (fun a b ha hb h => hinj a b (by omega) (by omega) h)
      have hne : ∀ i, i < n → wire n ≠ wire i := by
        intro i hi h
        exact absurd (hinj n i (by omega) (by omega) h) (by omega)
      rw [bandMatW_succ, Matrix.mul_assoc, ihn, Matrix.mul_smul, Matrix.mul_sum]
      have hterm : ∀ x ∈ Finset.range (2 ^ n),
          pad_u dim (wire n) hMatrix * f_to_vec dim (bandAssignW wire n x)
            = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (bandAssignW wire (n + 1) x)
              + (Real.sqrt 2 / 2 : ℂ)
                  • f_to_vec dim (bandAssignW wire (n + 1) (2 ^ n + x)) := by
        intro x hx
        rw [Finset.mem_range] at hx
        rw [f_to_vec_H_proved dim (wire n) hlt, bandAssignW_at_top wire x n hne,
          bandAssignW_snoc_false wire n x hx, bandAssignW_snoc_true wire n x hx]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← Finset.smul_sum, ← smul_add, smul_smul, ← pow_succ]
      rw [show (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add]

/-! ## §3b ★★★★★★ THE SAME BAND OVER AN ARBITRARY BACKGROUND

⚠⚠ **WHY THIS EXISTS.**  `bandMatW_on_zeros` starts from `|0…0⟩` — every wire `false`.  A real
program's Hadamard layer does NOT: `50_Shor.prog`'s `nparH(m, 0)` runs on
`|0⟩_q[0,m) ⊗ |rev(bits,1)⟩_q[m,m+bits) ⊗ |0⟩`, whose DATA band is non-zero.  All the layer needs is
that the wires IT opens are `false`; the rest of the register is carried through untouched.

★ NOTHING IS DUPLICATED: `bandAssignW` is the `bg = fun _ => false` instance (`bandOverW_false`),
and `bandMatW_on_zeros` is `bandMatW_on_band_zero` at that instance (`bandMatW_on_zeros'`). -/

/-- `bandAssignW` over a general BACKGROUND `bg`: the low `n` bits of `x` land on
    `wire 0 … wire (n-1)`; every other wire keeps its `bg` value. -/
def bandOverW (bg : Nat → Bool) (wire : Nat → Nat) : Nat → Nat → (Nat → Bool)
  | 0,     _ => bg
  | n + 1, x => update (bandOverW bg wire n x) (wire n) (Nat.testBit x n)

theorem bandOverW_zero (bg : Nat → Bool) (wire : Nat → Nat) (x : Nat) :
    bandOverW bg wire 0 x = bg := rfl

theorem bandOverW_succ (bg : Nat → Bool) (wire : Nat → Nat) (n x : Nat) :
    bandOverW bg wire (n + 1) x
      = update (bandOverW bg wire n x) (wire n) (Nat.testBit x n) := rfl

/-- ★★ **`bandAssignW` IS THE ZERO-BACKGROUND INSTANCE.**  So §3b adds a generalisation, not a
    second definition of the same object. -/
theorem bandOverW_false (wire : Nat → Nat) :
    ∀ n x, bandOverW (fun _ => false) wire n x = bandAssignW wire n x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih => intro x; rw [bandOverW_succ, bandAssignW_succ, ih x]

/-- the frame: a wire the family does not name below `n` keeps its background value. -/
theorem bandOverW_off (bg : Nat → Bool) (wire : Nat → Nat) (x : Nat) :
    ∀ n (w : Nat), (∀ i, i < n → w ≠ wire i) → bandOverW bg wire n x w = bg w := by
  intro n
  induction n with
  | zero => intro w _; rfl
  | succ k ih =>
      intro w hw
      rw [bandOverW_succ, update_neq _ _ _ _ (hw k (by omega))]
      exact ih w (fun i hi => hw i (by omega))

/-- ★ **THE VALUE ON THE BAND** — unchanged by the background, and INJECTIVITY is all it needs,
    exactly as `bandAssignW_at`.  This is the read every `_acts` proof performs. -/
theorem bandOverW_at (bg : Nat → Bool) (wire : Nat → Nat) (x : Nat) :
    ∀ n i, i < n → (∀ a b, a < n → b < n → wire a = wire b → a = b) →
      bandOverW bg wire n x (wire i) = Nat.testBit x i := by
  intro n
  induction n with
  | zero => intro i hi _; omega
  | succ k ih =>
      intro i hi hinj
      rw [bandOverW_succ]
      by_cases hik : i = k
      · subst hik; rw [update_eq]
      · rw [update_neq _ _ _ _ (fun h => hik (hinj i k (by omega) (by omega) h))]
        exact ih i (by omega) (fun a b ha hb h => hinj a b (by omega) (by omega) h)

/-- the wire about to be opened still reads its background — and when THAT is `false`, the
    Hadamard sign is `+1`, exactly as in the all-zero case. -/
theorem bandOverW_at_top_false (bg : Nat → Bool) (wire : Nat → Nat) (x n : Nat)
    (hne : ∀ i, i < n → wire n ≠ wire i) (hbg : bg (wire n) = false) :
    bandOverW bg wire n x (wire n) = false := by
  rw [bandOverW_off bg wire x n (wire n) hne]; exact hbg

theorem bandOverW_congr (bg : Nat → Bool) (wire : Nat → Nat) :
    ∀ n (x y : Nat), (∀ i, i < n → Nat.testBit x i = Nat.testBit y i) →
      bandOverW bg wire n x = bandOverW bg wire n y := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
      intro x y h
      rw [bandOverW_succ, bandOverW_succ, h k (by omega), ih x y (fun i hi => h i (by omega))]

theorem bandOverW_snoc_false (bg : Nat → Bool) (wire : Nat → Nat) (n x : Nat) (hx : x < 2 ^ n) :
    update (bandOverW bg wire n x) (wire n) false = bandOverW bg wire (n + 1) x := by
  rw [bandOverW_succ, Nat.testBit_lt_two_pow hx]

theorem bandOverW_snoc_true (bg : Nat → Bool) (wire : Nat → Nat) (n x : Nat) (hx : x < 2 ^ n) :
    update (bandOverW bg wire n x) (wire n) true = bandOverW bg wire (n + 1) (2 ^ n + x) := by
  have hlow : bandOverW bg wire n (2 ^ n + x) = bandOverW bg wire n x :=
    bandOverW_congr bg wire n _ _ (fun i hi => by rw [Nat.testBit_two_pow_add_gt hi])
  have htop : Nat.testBit (2 ^ n + x) n = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]; rfl
  rw [bandOverW_succ, htop, hlow]

/-- ★★★★★★★ **THE HADAMARD BAND ON AN ARBITRARY BACKGROUND.**  Its only hypothesis beyond
    `bandMatW_on_zeros`' is `hbg`: the wires the layer opens are `false` going in. -/
theorem bandMatW_on_band_zero (dim : Nat) (bg : Nat → Bool) (wire : Nat → Nat) :
    ∀ n, (∀ i, i < n → wire i < dim) →
      (∀ a b, a < n → b < n → wire a = wire b → a = b) →
      (∀ i, i < n → bg (wire i) = false) →
      bandMatW dim wire n * f_to_vec dim bg
        = ((Real.sqrt 2 / 2 : ℂ)) ^ n •
            ∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (bandOverW bg wire n x) := by
  intro n
  induction n with
  | zero =>
      intro _ _ _
      rw [bandMatW_zero, Matrix.one_mul, pow_zero, one_smul, pow_zero, Finset.sum_range_one]
      rfl
  | succ n ih =>
      intro hfit hinj hbg
      have hlt : wire n < dim := hfit n (by omega)
      have ihn := ih (fun i hi => hfit i (by omega))
        (fun a b ha hb h => hinj a b (by omega) (by omega) h)
        (fun i hi => hbg i (by omega))
      have hne : ∀ i, i < n → wire n ≠ wire i := by
        intro i hi h
        exact absurd (hinj n i (by omega) (by omega) h) (by omega)
      rw [bandMatW_succ, Matrix.mul_assoc, ihn, Matrix.mul_smul, Matrix.mul_sum]
      have hterm : ∀ x ∈ Finset.range (2 ^ n),
          pad_u dim (wire n) hMatrix * f_to_vec dim (bandOverW bg wire n x)
            = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (bandOverW bg wire (n + 1) x)
              + (Real.sqrt 2 / 2 : ℂ)
                  • f_to_vec dim (bandOverW bg wire (n + 1) (2 ^ n + x)) := by
        intro x hx
        rw [Finset.mem_range] at hx
        rw [f_to_vec_H_proved dim (wire n) hlt,
          bandOverW_at_top_false bg wire x n hne (hbg n (by omega)),
          bandOverW_snoc_false bg wire n x hx, bandOverW_snoc_true bg wire n x hx]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← Finset.smul_sum, ← smul_add, smul_smul, ← pow_succ]
      rw [show (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add]

/-- ★★ **AND THE ORIGINAL IS ITS `bg = false` INSTANCE** — kept as a corollary so the two
    statements cannot drift apart. -/
theorem bandMatW_on_zeros' (dim : Nat) (wire : Nat → Nat) (n : Nat)
    (hfit : ∀ i, i < n → wire i < dim)
    (hinj : ∀ a b, a < n → b < n → wire a = wire b → a = b) :
    bandMatW dim wire n * f_to_vec dim (fun _ => false)
      = ((Real.sqrt 2 / 2 : ℂ)) ^ n •
          ∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssignW wire n x) := by
  rw [bandMatW_on_band_zero dim (fun _ => false) wire n hfit hinj (fun _ _ => rfl)]
  exact congrArg _ (Finset.sum_congr rfl (fun x _ => by rw [bandOverW_false wire n x]))

/-! ## §4 NORMALISATION

★ MOVED HERE from `Ex1_ParallelH` §4 (2026-08-26) so the family version can use it; that file
`export`s the three names back into `Ex1`, so `FormalRV.QParam.Ex1.sqrt2_half_pow` still resolves
for its two outside callers.  Pure real analysis — nothing about bands. -/

theorem sqrt_two_pow (n : Nat) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

theorem sqrt2_half_eq_inv : (Real.sqrt 2 / 2 : ℂ) = 1 / (Real.sqrt 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have h : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast h.ne'
  have h3 : ((Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 2 := by
    have h : ((Real.sqrt 2 : ℝ)) * (Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
    exact_mod_cast h
  rw [div_eq_div_iff (by norm_num) h2, one_mul, h3]

/-- The Hadamard weight, `n` times over, is `2^(-n/2)`. -/
theorem sqrt2_half_pow (n : Nat) :
    ((Real.sqrt 2 / 2 : ℂ)) ^ n = (1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ) := by
  rw [sqrt2_half_eq_inv, div_pow, one_pow, sqrt_two_pow]
  push_cast
  rfl

/-- `2^(-n/2) · Σ_x |x⟩` over the family's `n` wires, everything else held at |0⟩. -/
noncomputable def uniformBandW (dim : Nat) (wire : Nat → Nat) (n : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) •
    ∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssignW wire n x)

theorem bandMatW_on_zeros_norm (dim : Nat) (wire : Nat → Nat) (n : Nat)
    (hfit : ∀ i, i < n → wire i < dim)
    (hinj : ∀ a b, a < n → b < n → wire a = wire b → a = b) :
    bandMatW dim wire n * f_to_vec dim (fun _ => false) = uniformBandW dim wire n := by
  rw [bandMatW_on_zeros dim wire n hfit hinj, uniformBandW, sqrt2_half_pow]

/-! ## §5 THE LOWERED OBJECT

⚠ `hBandComW … 0 = Com.cskip`, matching what a zero-trip loop actually lowers to — the same
choice, and the same reason, as `Ex1_ParallelH`'s `hBandCom`. -/

noncomputable def hBandComW (dim : Nat) (wire : Nat → Nat) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (hBandComW dim wire k) (Com.embedU (BaseUCom.H (wire k)))

theorem c_eval_hBandComW (dim : Nat) (wire : Nat → Nat) :
    ∀ (n : Nat) (ρ : DensityMat dim),
      c_eval (hBandComW dim wire n) ρ
        = bandMatW dim wire n * ρ * (bandMatW dim wire n).conjTranspose := by
  intro n
  induction n with
  | zero =>
      intro ρ
      show ρ = (1 : Square dim) * ρ * (1 : Square dim).conjTranspose
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  | succ n ih =>
      intro ρ
      show c_eval (Com.embedU (BaseUCom.H (wire n) : BaseUCom dim))
              (c_eval (hBandComW dim wire n) ρ) = _
      rw [c_eval_embedU, ih, uc_eval_H_eq_padW]
      show _ = pad_u dim (wire n) hMatrix * bandMatW dim wire n * ρ *
                (pad_u dim (wire n) hMatrix * bandMatW dim wire n).conjTranspose
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-! ## §3 ANTI-COLLAPSE — the `2^n` summands are DISTINCT BASIS STATES

⚠ Distinct wire ASSIGNMENTS is not enough: `f_to_vec` reads only wires `[0, dim)`, so two
assignments differing outside the register would name the same basis vector.  This closes that
gap, so "uniform superposition over `2^n` states" is a claim about `2^n` distinct ones. -/

theorem bandAssignW_inj (wire : Nat → Nat) (n x y : Nat)
    (hinj : ∀ a b, a < n → b < n → wire a = wire b → a = b)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : bandAssignW wire n x = bandAssignW wire n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hc := congrFun h (wire i)
    rw [bandAssignW_at wire x n i hi hinj, bandAssignW_at wire y n i hi hinj] at hc
    exact hc
  · rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))]

end FormalRV.QParam.Ex1W
