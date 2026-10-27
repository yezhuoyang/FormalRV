import Mathlib
import FormalRV.Examples.Grover.GadgetSpec

/-!
# Grover level 3: the closed form of the marked amplitude

This module is the circuit-free third level of the Grover success proof and works on the two-real amplitude
summary only, with no `Circ`, `c_eval` or `Matrix`. `rawStep` is one Grover iterate on the (marked, unmarked)
amplitude pair, `rot` the rotation by `2θ` and `phys` the change of variables between them; `rot_closed` and
`rawStep_iterate` give the closed form, so that `groverAmp n k`, the pair after `k` iterates from the uniform
state, is `(sin((2k+1)θ), cos((2k+1)θ) / √(2^n - 1))` with `θ = groverAngle n` (`groverAmp_closed`). The
headline `groverProb_eq_sq` proves `groverProb n k = (groverAmp n k).1 ^ 2` for `2 ≤ n` (`groverProb_eq_sq_of`
needs only `1 < 2^n`), the `L2Shim` section joins the iterate to a local copy of L2's recursion, also at L2's
natural-number base (`aSeqR_eq_groverAmp_natCast`), and controls at `n = 2` and `n = 3` close the file.

The proof has three levels: L1, circuit to state (one iterate maps `superOf S α F` to `superOf S α' F`);
L2, state to amplitudes (the unmarked amplitudes stay equal, leaving a two-real linear recurrence,
`Grover/L2.lean`); L3, this file, amplitudes to `a k = sin((2k+1)θ)`. `groverProb` is the reference
value inside the shipped `groverS`, so `groverProb_eq_sq` says that the paper's `sin²((2k+1)θ)` is the
squared marked amplitude. The `2 ≤ n` that `GroverW.hn` supplies is carried, not needed:
`one_lt_two_pow_of_ne_zero` and `groverProb_eq_sq_of_ne_zero` need only `n ≠ 0`.

## Scope

`rawStep_apply` restates `rawStep` (closed by `ring`); that `rawStep` is what one iterate of the program
does is proved in L2 (`l1Update_twoValR`), not here. `L2Shim` (§7) is a local copy of L2's recursion
kept so the join can be stated; it is a self-consistency check, not an import. At `n = 2` the unmarked
amplitude vanishes (`groverAmp 2 1 = (1, 0)`), so a wrong `/√(N−1)` denominator would pass there; the
`n = 3` controls (`groverAmp_three_zero`, `groverAmp_three_one`) discriminate. `twoTheta_satisfiable`
exhibits `θ = arcsin (1/√N)` at every `1 < N`, so the general lemmas are not vacuous. Every control is a
theorem: the file uses no `sorry`, `decide`, `native_decide` or `#guard`.
-/

namespace FormalRV.Examples.Grover.Spec.L3
open FormalRV.QParamSpec

open Real

/-! ## §1.  THE TWO RECURRENCES -/

/-- **ONE GROVER ITERATE ON THE TWO-REAL SUMMARY.**  Oracle = sign flip at the marked
amplitude (`p.1 ↦ −p.1`); diffusion = inversion about the mean, `α' x = 2μ − α x` with
`μ = (∑ α)/N` taken AFTER the flip, i.e. `μ = (−p.1 + (N−1)·p.2)/N`.

No projector, no subspace, no operator `2|ψ⟩⟨ψ| − I`. -/
noncomputable def rawStep (N : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ( 2 * ((-p.1 + (N - 1) * p.2) / N) + p.1,
    2 * ((-p.1 + (N - 1) * p.2) / N) - p.2 )

/-- `rawStep` restated in the brief's words.  A restatement, not a certification. -/
theorem rawStep_apply (N a b μ : ℝ) (hμ : μ = (-a + (N - 1) * b) / N) :
    rawStep N (a, b) = (2 * μ - (-a), 2 * μ - b) := by
  subst hμ
  rw [Prod.ext_iff]
  exact ⟨by simp only [rawStep]; ring, by simp only [rawStep]⟩

/-- The raw step in explicit linear-combination form — and it is NOT a rotation. -/
theorem rawStep_matrix {N : ℝ} (hN : N ≠ 0) (a b : ℝ) :
    rawStep N (a, b)
      = ( (1 - 2/N) * a + (2*(N-1)/N) * b,
          (-2/N) * a + (1 - 2/N) * b ) := by
  simp only [rawStep, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

/-- The rotation by `2θ` in the plane. -/
noncomputable def rot (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (  p.1 * Real.cos (2 * θ) + p.2 * Real.sin (2 * θ),
    -p.1 * Real.sin (2 * θ) + p.2 * Real.cos (2 * θ) )

/-- The change of variables that turns the rotation into the physics. -/
noncomputable def phys (N : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 / Real.sqrt (N - 1))

/-! ## §2.  THE CLOSED FORM OF THE ROTATION. -/

/-- `k` rotations by `2θ` starting at `(sin θ, cos θ)` land at `(sin((2k+1)θ), cos((2k+1)θ))`. -/
theorem rot_closed (θ : ℝ) (k : ℕ) :
    (rot θ)^[k] (Real.sin θ, Real.cos θ)
      = (Real.sin ((2 * (k : ℝ) + 1) * θ), Real.cos ((2 * (k : ℝ) + 1) * θ)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have h : (2 * ((k : ℕ) + 1 : ℕ) + 1 : ℝ) * θ = (2 * (k : ℝ) + 1) * θ + 2 * θ := by
      push_cast; ring
    rw [Prod.ext_iff]
    refine ⟨?_, ?_⟩ <;>
      simp only [rot, h, Real.sin_add, Real.cos_add] <;> ring

/-! ## §3.  THE BRIDGE. -/

section TwoTheta
variable {N θ : ℝ}

theorem sin_two_theta (hN : 1 < N)
    (hsin : Real.sin θ = 1 / Real.sqrt N)
    (hcos : Real.cos θ = Real.sqrt (N - 1) / Real.sqrt N) :
    Real.sin (2 * θ) = 2 * Real.sqrt (N - 1) / N := by
  have hN0 : (0:ℝ) < N := by linarith
  have hs0 : Real.sqrt N ≠ 0 := by positivity
  rw [Real.sin_two_mul, hsin, hcos]
  field_simp
  rw [Real.sq_sqrt hN0.le]

theorem cos_two_theta (hN : 1 < N)
    (hcos : Real.cos θ = Real.sqrt (N - 1) / Real.sqrt N) :
    Real.cos (2 * θ) = 1 - 2 / N := by
  have hN0 : (0:ℝ) < N := by linarith
  rw [Real.cos_two_mul, hcos, div_pow, Real.sq_sqrt (by linarith : (0:ℝ) ≤ N - 1),
    Real.sq_sqrt hN0.le]
  field_simp; ring

/-- **THE BRIDGE.**  Sign flip + inversion about the mean = rotation by `2θ`. -/
theorem rawStep_phys (hN : 1 < N)
    (hsin : Real.sin θ = 1 / Real.sqrt N)
    (hcos : Real.cos θ = Real.sqrt (N - 1) / Real.sqrt N) (p : ℝ × ℝ) :
    rawStep N (phys N p) = phys N (rot θ p) := by
  have hN0 : (0:ℝ) < N := by linarith
  have hr0 : (0:ℝ) < Real.sqrt (N - 1) := Real.sqrt_pos.mpr (by linarith)
  have hr : Real.sqrt (N - 1) * Real.sqrt (N - 1) = N - 1 := Real.mul_self_sqrt (by linarith)
  simp only [rawStep, phys, rot, cos_two_theta hN hcos, sin_two_theta hN hsin hcos, Prod.ext_iff]
  refine ⟨?_, ?_⟩
  · field_simp
    linear_combination (-2 * p.2) * hr
  · field_simp
    ring

/-- The bridge, iterated. -/
theorem rawStep_iterate (hN : 1 < N)
    (hsin : Real.sin θ = 1 / Real.sqrt N)
    (hcos : Real.cos θ = Real.sqrt (N - 1) / Real.sqrt N) (k : ℕ) (p : ℝ × ℝ) :
    (rawStep N)^[k] (phys N p) = phys N ((rot θ)^[k] p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      rawStep_phys hN hsin hcos]

/-- The uniform start. -/
theorem phys_start (hN : 1 < N)
    (hsin : Real.sin θ = 1 / Real.sqrt N)
    (hcos : Real.cos θ = Real.sqrt (N - 1) / Real.sqrt N) :
    phys N (Real.sin θ, Real.cos θ) = (1 / Real.sqrt N, 1 / Real.sqrt N) := by
  have hr0 : (0:ℝ) < Real.sqrt (N - 1) := Real.sqrt_pos.mpr (by linarith)
  have hs0 : (0:ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  simp only [phys, Prod.ext_iff]
  refine ⟨hsin, ?_⟩
  rw [hcos]
  field_simp

/-- **THE NORMALISATION IS PRESERVED** — `a² + (N−1)b² = 1` at every `k`. -/
theorem norm_iterate (hN : 1 < N)
    (hsin : Real.sin θ = 1 / Real.sqrt N)
    (hcos : Real.cos θ = Real.sqrt (N - 1) / Real.sqrt N) (k : ℕ) :
    ((rawStep N)^[k] (1 / Real.sqrt N, 1 / Real.sqrt N)).1 ^ 2
      + (N - 1) * ((rawStep N)^[k] (1 / Real.sqrt N, 1 / Real.sqrt N)).2 ^ 2 = 1 := by
  have hr0 : (0:ℝ) < Real.sqrt (N - 1) := Real.sqrt_pos.mpr (by linarith)
  have hr : Real.sqrt (N - 1) ^ 2 = N - 1 := Real.sq_sqrt (by linarith)
  rw [← phys_start hN hsin hcos, rawStep_iterate hN hsin hcos, rot_closed]
  simp only [phys]
  rw [div_pow, hr]
  have hne : (N - 1) ≠ 0 := by intro h; rw [h] at hr; nlinarith [hr0]
  field_simp
  exact Real.sin_sq_add_cos_sq _

/-- **NON-VACUITY OF `hsin`/`hcos` AT EVERY `1 < N`** (audit addition).  The general lemmas of
this section were only ever witnessed at `N = 2^n`.  `θ = arcsin (1/√N)` witnesses them at every
label count, so `sin_two_theta`, `cos_two_theta`, `rawStep_phys`, `phys_start` and `norm_iterate`
are non-vacuous off the powers of two. -/
theorem twoTheta_satisfiable (hN : 1 < N) :
    Real.sin (Real.arcsin (1 / Real.sqrt N)) = 1 / Real.sqrt N ∧
    Real.cos (Real.arcsin (1 / Real.sqrt N)) = Real.sqrt (N - 1) / Real.sqrt N := by
  have hN0 : (0:ℝ) < N := by linarith
  have h1 : (1:ℝ) ≤ Real.sqrt N := by
    have := Real.sqrt_le_sqrt hN.le
    simpa using this
  have hb1 : 1 / Real.sqrt N ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hb2 : -1 ≤ 1 / Real.sqrt N := by
    have : (0:ℝ) ≤ 1 / Real.sqrt N := by positivity
    linarith
  refine ⟨Real.sin_arcsin hb2 hb1, ?_⟩
  rw [Real.cos_arcsin, div_pow, one_pow, Real.sq_sqrt hN0.le]
  rw [show (1:ℝ) - 1/N = (N-1)/N by field_simp]
  exact Real.sqrt_div (by linarith) _

end TwoTheta

/-! ## §4.  THE INSTANCE: `N = 2^n`, `θ = groverAngle n = arcsin (1/√(2^n))`. -/

theorem one_le_two_pow (n : ℕ) : (1:ℝ) ≤ (2:ℝ) ^ n := one_le_pow₀ (by norm_num)

theorem one_le_sqrt_two_pow (n : ℕ) : (1:ℝ) ≤ Real.sqrt ((2:ℝ) ^ n) := by
  have := Real.sqrt_le_sqrt (one_le_two_pow n)
  simpa using this

/-- The `Real.sin_arcsin` side conditions, DISCHARGED — at every `n`, no hypothesis. -/
theorem arcsin_arg_bounds (n : ℕ) :
    -1 ≤ 1 / Real.sqrt ((2:ℝ) ^ n) ∧ 1 / Real.sqrt ((2:ℝ) ^ n) ≤ 1 := by
  have h1 : (1:ℝ) ≤ Real.sqrt ((2:ℝ) ^ n) := one_le_sqrt_two_pow n
  constructor
  · have : (0:ℝ) ≤ 1 / Real.sqrt ((2:ℝ) ^ n) := by positivity
    linarith
  · rw [div_le_one (by linarith)]; linarith

theorem sin_groverAngle (n : ℕ) :
    Real.sin (groverAngle n) = 1 / Real.sqrt ((2:ℝ) ^ n) :=
  Real.sin_arcsin (arcsin_arg_bounds n).1 (arcsin_arg_bounds n).2

theorem cos_groverAngle (n : ℕ) :
    Real.cos (groverAngle n) = Real.sqrt ((2:ℝ) ^ n - 1) / Real.sqrt ((2:ℝ) ^ n) := by
  have hpos : (0:ℝ) < (2:ℝ) ^ n := by positivity
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ n := one_le_two_pow n
  rw [groverAngle, Real.cos_arcsin, div_pow, one_pow, Real.sq_sqrt hpos.le]
  rw [show (1 : ℝ) - 1 / (2:ℝ) ^ n = ((2:ℝ) ^ n - 1) / (2:ℝ) ^ n by field_simp]
  exact Real.sqrt_div (by linarith) _

theorem one_lt_two_pow {n : ℕ} (hn : 2 ≤ n) : (1:ℝ) < (2:ℝ) ^ n :=
  one_lt_pow₀ (by norm_num) (by omega)

/-- AUDIT ADDITION — the header's `2 ≤ n` honesty note, as a THEOREM: `n ≠ 0` already buys it. -/
theorem one_lt_two_pow_of_ne_zero {n : ℕ} (hn : n ≠ 0) : (1:ℝ) < (2:ℝ) ^ n :=
  one_lt_pow₀ (by norm_num) hn

/-! ## §5.  THE HEADLINE. -/

/-- **THE GROVER AMPLITUDE PAIR AFTER `k` ITERATES**, from the uniform state. -/
noncomputable def groverAmp (n k : ℕ) : ℝ × ℝ :=
  (rawStep ((2:ℝ) ^ n))^[k] (1 / Real.sqrt ((2:ℝ) ^ n), 1 / Real.sqrt ((2:ℝ) ^ n))

/-- **THE CLOSED FORM, AT THE MINIMAL HYPOTHESIS** (audit addition).  Everything the headline
needs is `1 < 2^n`; `2 ≤ n` was never required. -/
theorem groverAmp_closed_of {n : ℕ} (hN : (1:ℝ) < (2:ℝ) ^ n) (k : ℕ) :
    groverAmp n k
      = ( Real.sin ((2 * (k : ℝ) + 1) * groverAngle n),
          Real.cos ((2 * (k : ℝ) + 1) * groverAngle n) / Real.sqrt ((2:ℝ) ^ n - 1) ) := by
  rw [groverAmp, ← phys_start hN (sin_groverAngle n) (cos_groverAngle n),
    rawStep_iterate hN (sin_groverAngle n) (cos_groverAngle n), rot_closed]
  rfl

/-- **THE CLOSED FORM** (original statement, now a corollary). -/
theorem groverAmp_closed {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    groverAmp n k
      = ( Real.sin ((2 * (k : ℝ) + 1) * groverAngle n),
          Real.cos ((2 * (k : ℝ) + 1) * groverAngle n) / Real.sqrt ((2:ℝ) ^ n - 1) ) :=
  groverAmp_closed_of (one_lt_two_pow hn) k

theorem groverAmp_fst {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (groverAmp n k).1 = Real.sin ((2 * (k : ℝ) + 1) * groverAngle n) := by
  rw [groverAmp_closed hn]

/-- **THE BRIDGE GROVER'S SPEC NEEDS**, at the minimal hypothesis (audit addition). -/
theorem groverProb_eq_sq_of {n : ℕ} (hN : (1:ℝ) < (2:ℝ) ^ n) (k : ℕ) :
    groverProb n k = (groverAmp n k).1 ^ 2 := by
  rw [groverAmp_closed_of hN, groverProb]

/-- The same, at `n ≠ 0` (audit addition). -/
theorem groverProb_eq_sq_of_ne_zero {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    groverProb n k = (groverAmp n k).1 ^ 2 :=
  groverProb_eq_sq_of (one_lt_two_pow_of_ne_zero hn) k

/-- **THE BRIDGE GROVER'S SPEC NEEDS** (original statement). -/
theorem groverProb_eq_sq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    groverProb n k = (groverAmp n k).1 ^ 2 :=
  groverProb_eq_sq_of (one_lt_two_pow hn) k

/-- The normalisation, at the instance. -/
theorem groverAmp_normalised {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (groverAmp n k).1 ^ 2 + ((2:ℝ) ^ n - 1) * (groverAmp n k).2 ^ 2 = 1 :=
  norm_iterate (one_lt_two_pow hn) (sin_groverAngle n) (cos_groverAngle n) k

/-! ## §6.  COMPILED CONTROLS. -/

theorem groverAmp_two_zero : groverAmp 2 0 = (1/2, 1/2) := by
  rw [groverAmp]
  rw [show ((2:ℝ)^(2:ℕ)) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- `n = 2, k = 1`: Grover on four elements is EXACT.  Rational arithmetic only. -/
theorem groverAmp_two_one : groverAmp 2 1 = (1, 0) := by
  have h : groverAmp 2 1 = rawStep ((2:ℝ)^(2:ℕ)) (groverAmp 2 0) := by
    rw [groverAmp, groverAmp, Function.iterate_succ_apply']
  rw [h, groverAmp_two_zero]
  norm_num [rawStep]

/-- **INDEPENDENT CROSS-CHECK** against the repository's `groverProb_two_one`. -/
theorem groverProb_two_one_via_recurrence : groverProb 2 1 = 1 := by
  rw [groverProb_eq_sq (by norm_num) 1, groverAmp_two_one]; norm_num

theorem groverProb_two_zero_via_recurrence : groverProb 2 0 = 1 / 4 := by
  rw [groverProb_eq_sq (by norm_num) 0, groverAmp_two_zero]; norm_num

/-- **NEGATIVE CONTROL.**  The iterate actually MOVES the pair. -/
theorem control_step_is_not_identity : groverAmp 2 1 ≠ groverAmp 2 0 := by
  rw [groverAmp_two_one, groverAmp_two_zero]
  simp only [ne_eq, Prod.mk.injEq, not_and]
  intro h
  norm_num at h

theorem control_sin_groverAngle_vs_pi_six :
    Real.sin (groverAngle 2) = Real.sin (Real.pi / 6) := by
  rw [sin_groverAngle, Real.sin_pi_div_six,
    show ((2:ℝ)^(2:ℕ)) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

/-- **FALSIFIER FOR THE "IT IS JUST A ROTATION" READING.** -/
theorem control_raw_step_is_not_orthogonal :
    (groverAmp 2 0).1 ^ 2 + (groverAmp 2 0).2 ^ 2
      ≠ (groverAmp 2 1).1 ^ 2 + (groverAmp 2 1).2 ^ 2 := by
  rw [groverAmp_two_zero, groverAmp_two_one]
  norm_num

/-- AUDIT ADDITION — `rawStep_matrix`'s `hN : N ≠ 0` is LOAD-BEARING, not decoration: at `N = 0`
the conclusion is FALSE (LHS `(0, −1)`, RHS `(0, 1)`). -/
theorem control_rawStep_matrix_needs_hN :
    rawStep 0 (0, 1)
      ≠ ((1 - 2/(0:ℝ))*0 + (2*((0:ℝ)-1)/0)*1, (-2/(0:ℝ))*0 + (1 - 2/(0:ℝ))*1) := by
  simp only [rawStep, ne_eq, Prod.mk.injEq, not_and]
  intro _
  norm_num

/-! ## §7.  THE JOIN WITH L2.

`L2Shim` is a verbatim copy of `L2_recurrence.lean:145-153` (diffed against the file; the copy is
faithful).  WHEN THE TWO FILES MERGE, DELETE THIS SHIM and re-point `ampPairR_eq_iterate` at the
real `L2.ampPairR`; the proof body does not change.

These theorems relate L3's `Function.iterate` to a LOCAL COPY of L2's recursion.  They are a
self-consistency check on text in this file, not a verified import from L2.  No circuit, no
`superOf`, no `c_eval` occurs anywhere in this file. -/

namespace L2Shim

noncomputable def stepAR (N a b : ℝ) : ℝ := 2 * ((-a + (N - 1) * b) / N) + a
noncomputable def stepBR (N a b : ℝ) : ℝ := 2 * ((-a + (N - 1) * b) / N) - b

noncomputable def ampPairR (N : ℝ) (p₀ : ℝ × ℝ) : Nat → ℝ × ℝ
  | 0 => p₀
  | k + 1 => (stepAR N (ampPairR N p₀ k).1 (ampPairR N p₀ k).2,
              stepBR N (ampPairR N p₀ k).1 (ampPairR N p₀ k).2)

noncomputable def aSeqR (N : ℝ) (p₀ : ℝ × ℝ) (k : Nat) : ℝ := (ampPairR N p₀ k).1

end L2Shim

/-- L2's structural recursion and L3's `Function.iterate` are the same sequence, at every `N`,
every start, every `k`.  No hypothesis. -/
theorem ampPairR_eq_iterate (N : ℝ) (p₀ : ℝ × ℝ) (k : ℕ) :
    L2Shim.ampPairR N p₀ k = (rawStep N)^[k] p₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem aSeqR_eq_groverAmp (n k : ℕ) :
    L2Shim.aSeqR ((2:ℝ)^n) (1 / Real.sqrt ((2:ℝ) ^ n), 1 / Real.sqrt ((2:ℝ) ^ n)) k
      = (groverAmp n k).1 := by
  rw [L2Shim.aSeqR, ampPairR_eq_iterate, groverAmp]

/-- The level-3 chain: the shipped `groverProb n k` is the square of the shim's marked-amplitude
sequence.  NOT "the whole chain" — no L1 object appears in this file. -/
theorem groverProb_eq_aSeqR_sq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    groverProb n k
      = (L2Shim.aSeqR ((2:ℝ)^n) (1 / Real.sqrt ((2:ℝ) ^ n), 1 / Real.sqrt ((2:ℝ) ^ n)) k) ^ 2 := by
  rw [aSeqR_eq_groverAmp, groverProb_eq_sq hn]

/-! ## §8.  AUDIT ADDITIONS.

Everything below was added by the re-run/refutation pass.  §8.1 closes a VERIFIED seam defect;
§8.2 exercises the closed form's second component, which every §6 control leaves at zero. -/

/-! ### §8.1  THE L2 CAST SEAM — a real gap, closed.

`L2_recurrence.lean:402` exports the base `((2 ^ n : ℕ) : ℝ)`, NOT `(2:ℝ) ^ n`.  Running §7's join
against L2's actual base fails:

    rewrite failed: Did not find an occurrence of the pattern
      aSeqR (2 ^ ?n) (1 / √(2 ^ ?n), 1 / √(2 ^ ?n)) ?k
    in the target expression
      aSeqR ↑(2 ^ n) (1 / √(2 ^ n), 1 / √(2 ^ n)) k = (groverAmp n k).1

The two lemmas below are stated at L2's EXACT base, so the merge needs no cast juggling. -/

theorem natCast_two_pow (n : ℕ) : ((2 ^ n : ℕ) : ℝ) = (2:ℝ) ^ n := by push_cast; ring

/-- §7's join, at L2's ACTUAL base. -/
theorem aSeqR_eq_groverAmp_natCast (n k : ℕ) :
    L2Shim.aSeqR ((2 ^ n : ℕ) : ℝ) (1 / Real.sqrt ((2:ℝ) ^ n), 1 / Real.sqrt ((2:ℝ) ^ n)) k
      = (groverAmp n k).1 := by
  rw [natCast_two_pow, aSeqR_eq_groverAmp]

/-- The level-3 chain at L2's ACTUAL base — this is the statement that composes with
`L2.grover_readout_from_uniform`. -/
theorem groverProb_eq_aSeqR_sq_natCast {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    groverProb n k
      = (L2Shim.aSeqR ((2 ^ n : ℕ) : ℝ)
          (1 / Real.sqrt ((2:ℝ) ^ n), 1 / Real.sqrt ((2:ℝ) ^ n)) k) ^ 2 := by
  rw [aSeqR_eq_groverAmp_natCast, groverProb_eq_sq hn]

/-- …and at the minimal hypothesis `n ≠ 0`. -/
theorem groverProb_eq_aSeqR_sq_natCast_ne_zero {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    groverProb n k
      = (L2Shim.aSeqR ((2 ^ n : ℕ) : ℝ)
          (1 / Real.sqrt ((2:ℝ) ^ n), 1 / Real.sqrt ((2:ℝ) ^ n)) k) ^ 2 := by
  rw [aSeqR_eq_groverAmp_natCast, groverProb_eq_sq_of_ne_zero hn]

/-! ### §8.2  `n = 3` — THE CONTROL WHERE THE UNMARKED AMPLITUDE IS NONZERO.

Every §6 control is at `n = 2`, where `groverAmp 2 1 = (1, 0)`: the second component vanishes, so
the `/√(N−1)` half of `groverAmp_closed` is never tested.  At `n = 3` it does not vanish. -/

theorem groverAmp_three_zero : groverAmp 3 0 = (1/Real.sqrt 8, 1/Real.sqrt 8) := by
  rw [groverAmp]; norm_num

/-- Pure `rawStep` arithmetic, no trigonometry: `μ = 3s/4`, so `a' = 5s/2` and `b' = s/2`. -/
theorem groverAmp_three_one :
    groverAmp 3 1 = (5/(2*Real.sqrt 8), 1/(2*Real.sqrt 8)) := by
  have h : groverAmp 3 1 = rawStep ((2:ℝ)^(3:ℕ)) (groverAmp 3 0) := by
    rw [groverAmp, groverAmp, Function.iterate_succ_apply']
  rw [h, groverAmp_three_zero]
  have h8 : Real.sqrt 8 ≠ 0 := by positivity
  simp only [rawStep, Prod.mk.injEq]
  norm_num
  constructor <;> field_simp <;> ring

/-- **THE SECOND COMPONENT, EXERCISED.**  Combining the rational value above with
`groverAmp_closed` forces a non-trivial trig identity that is FALSE for any denominator other
than `√(2³ − 1) = √7`.  A wrong `phys` would be caught here — and by nothing in §6. -/
theorem sin_cos_three_groverAngle_three :
    Real.sin (3 * groverAngle 3) = 5 / (2 * Real.sqrt 8)
      ∧ Real.cos (3 * groverAngle 3) = Real.sqrt 7 / (2 * Real.sqrt 8) := by
  have h := (groverAmp_three_one).symm.trans (groverAmp_closed (n := 3) (by norm_num) 1)
  rw [Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  norm_num at h1 h2
  have h7 : (0:ℝ) < Real.sqrt 7 := by positivity
  have h8 : (0:ℝ) < Real.sqrt 8 := by positivity
  constructor
  · linarith [h1]
  · field_simp at h2 ⊢
    linarith [h2]

/-- The normalisation at `n = 3`, where BOTH terms are nonzero: `(5/(2√8))² + 7·(1/(2√8))² = 1`. -/
theorem groverAmp_three_one_normalised :
    (groverAmp 3 1).1 ^ 2 + ((2:ℝ) ^ (3:ℕ) - 1) * (groverAmp 3 1).2 ^ 2 = 1 :=
  groverAmp_normalised (by norm_num) 1

/-- …and the second component really is nonzero, so the previous line is not `x + 0 = 1`. -/
theorem groverAmp_three_one_snd_ne_zero : (groverAmp 3 1).2 ≠ 0 := by
  rw [groverAmp_three_one]
  show (1:ℝ)/(2*Real.sqrt 8) ≠ 0
  positivity

end FormalRV.Examples.Grover.Spec.L3

/-! ## §9.  THE VERIFIER GATE -/

#verify_clean FormalRV.Examples.Grover.Spec.L3.groverProb_eq_sq
#verify_clean FormalRV.Examples.Grover.Spec.L3.groverProb_eq_sq_of
#verify_clean FormalRV.Examples.Grover.Spec.L3.groverProb_eq_sq_of_ne_zero
#verify_clean FormalRV.Examples.Grover.Spec.L3.groverAmp_closed
#verify_clean FormalRV.Examples.Grover.Spec.L3.groverAmp_closed_of
#verify_clean FormalRV.Examples.Grover.Spec.L3.groverAmp_normalised
#verify_clean FormalRV.Examples.Grover.Spec.L3.twoTheta_satisfiable
#verify_clean FormalRV.Examples.Grover.Spec.L3.groverAmp_three_one_snd_ne_zero
