import FormalRV.Descent.ApproxError
-- §3 needs a strict upper bound on π.  `Real.pi_le_four` (≤) comes in with the trigonometric
--   basics; `Real.pi_lt_four` (<) lives here and is not otherwise reachable, and the dichotomy
--   below is false without strictness.
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Synthesis error bound `synthEps` for small-angle rotations

This module defines the per-rotation synthesis error `synthEps k` for a `π/2^k` rotation with `k ≥ 4`,
the only source of approximation error at this layer, and proves it sound: `synthEps_bounds_drop` and
`truncation_circuit_bound` show it bounds the error of dropping the rotation, and `synthEps_pos` and
`synthEps_lt_one` that it is nontrivial. Under the assumed Ross-Selinger policy `RSPolicy`, `synthEpsRS`
gives a tighter value (`synthEpsRS_le`, `rs_bound_antitone`). `nat_bound_unsound_or_trivial` and
`zero_is_not_a_bound` show why the artifact cannot carry the number as a natural.

Rotations by `π/2`, `π/4` and `π/8` are exact in Clifford+T (Pauli, `S`, `T`), and with a perfect
distilled `|T⟩` a T-injection adds no error, so a Toffoli-only gadget is exact. A rotation by `π/2^k`
with `k ≥ 4` has no exact Clifford+T form and must be replaced by a finite sequence, which is why only
the rotation instruction contributes `synthEps`.

§1 fixes the truncation policy, which emits nothing for the rotation. Its cost is already proved:
`dropRotationError_le` (`‖e^{iθ} − 1‖ ≤ |θ|`), `prod_dist_le` (errors inside a product add) and
`aqft_circuit_error_le` (the assembled bound). So `synthEps k = π/2^k`, and a circuit's total is the sum
over the dropped rotations, the shape of the `.qppm` `within ‖·‖ ≤ …` clause. The bound is sound but not
tight; a real synthesiser such as Ross-Selinger does better, but its bound is not proved in this
repository, so §2 assumes it (`RSPolicy`). `synthEps` stays an array parameter of the artifact so that
another synthesiser can bind it differently; this module shows that one sound binding exists.
-/

namespace FormalRV.QParamSpecPPM.SynthError

open FormalRV.Framework.ApproxQFT

-- The norm is scoped and must be opened.  `‖·‖` on matrices is not a default instance; without
--   this the statements below fail to elaborate at all.  It is the L2 operator norm — the same one
--   `Descent/ApproxError.lean` opens, so both files mean the same thing by `‖·‖`.
open scoped Matrix.Norms.L2Operator

/-- **The truncation policy's per-rotation error.**  Dropping `Rz(π/2^k)` costs at most `π/2^k`.

This is the value the `.qppm` artifacts' `synthEps[k]` may be bound to. -/
noncomputable def synthEps (k : ℕ) : ℝ := Real.pi / 2 ^ k

/-- **Sound.**  The policy's declared cost really does bound the error it incurs — by
`dropRotationError_le`, not by assumption.

Stated for the scalar phase because that is where the repo's theorem lives: the rotation's only
non-identity entry is `e^{iθ}`, so this is the matrix error of dropping it. -/
theorem synthEps_bounds_drop (k : ℕ) :
    ‖Complex.exp ((Real.pi / 2 ^ k : ℝ) * Complex.I) - 1‖ ≤ synthEps k := by
  have h := dropRotationError_le (Real.pi / 2 ^ k)
  rwa [abs_of_nonneg (by positivity)] at h

/-- **Positive, and shrinking.**  A budget that could be zero or negative would make the `within`
clause satisfiable by anything. -/
theorem synthEps_pos (k : ℕ) : 0 < synthEps k := by
  unfold synthEps; positivity

/-- **The circuit-level claim, which is what the `.qppm` clause actually says.**

If a compiler drops every rotation from cutoff `c` onward, the compiled circuit differs from the
exact one by at most `2π/2^c` in the L2 operator norm.  Not re-proved here — this is
`aqft_circuit_error_le`, and the point of stating it is that the spec layer's `within` clause is a
consequence of an existing theorem rather than a new assumption. -/
theorem truncation_circuit_bound {d : ℕ} (c n : ℕ) (hcn : c ≤ n)
    (Us Vs : List (Matrix (Fin d) (Fin d) ℂ))
    (hone : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1)
    (hlen : Us.length = Vs.length)
    (hU : ∀ U ∈ Us, ‖U‖ ≤ 1) (hV : ∀ V ∈ Vs, ‖V‖ ≤ 1)
    (hdrop : ((Us.zip Vs).map (fun p => ‖p.1 - p.2‖)).sum
              ≤ ∑ m ∈ Finset.Ico c n, synthEps m) :
    ‖Us.prod - Vs.prod‖ ≤ 2 * Real.pi / 2 ^ c :=
  FormalRV.Descent.Approx.aqft_circuit_error_le c n hcn Us Vs hone hlen hU hV hdrop

/-! ## §2. The tight policy — Ross–Selinger, assumed.

§1's `π/2^k` is truncation: sound, proved, and it emits no `T` gates at all, so it is the bound you
get for spending nothing.  A real synthesiser spends `T` gates and does exponentially better.

Ross–Selinger (2016, *Optimal ancilla-free Clifford+T approximation of z-rotations*): for any
`z`-rotation and any `ε > 0` there is an ancilla-free Clifford+T circuit within `ε` using

    T-count  ≤  3·log₂(1/ε) + O(log log(1/ε))

which inverted says a budget of `t` T gates buys error about `2^(−(t−K)/3)`.

**This is assumed, not proved, and it is carried as a hypothesis rather than an `axiom`.**
`#verify_clean` fails on any custom axiom, so declaring one would silently cost every downstream
result its clean-proof status.  A structure costs nothing globally and forces each use site to say
that it is relying on this — which is what "assumed" should look like.

It is the right shape for the artifact.  A `ppmrot` already declares `tSynth[e]`, its T-count.
Under this policy the error is a function of that declared budget — the file's own number — rather
than of the angle.  Truncation cannot say that: it spends no T gates, so its error is fixed by `k`
alone and no budget can improve it. -/

/-- **The Ross–Selinger synthesis law, as a hypothesis.**  A policy supplying, for each T-budget
`t`, an achievable error `eps t`, subject to the assumed scaling. -/
structure RSPolicy where
  /-- The additive constant absorbing the `O(log log(1/ε))` term. -/
  K : ℝ
  /-- The error achievable with a budget of `t` T gates. -/
  eps : ℕ → ℝ
  /-- A zero or negative budget would make `within` satisfiable by anything. -/
  eps_pos : ∀ t, 0 < eps t
  /-- The assumed law: `t` T gates buy error at most `2^(−(t−K)/3)`. -/
  eps_le : ∀ t : ℕ, eps t ≤ (2 : ℝ) ^ (-((t : ℝ) - K) / 3)

/-- **The budget is monotone — more `T` gates cannot buy a worse bound.**

Not free from `eps_le`, which bounds each `eps t` separately and would permit a policy whose
error jumped up at a larger budget.  A `within` clause built on such a policy could be tightened by
spending less, which is nonsense; so this is proved about the bound itself, which is what the
artifact's figure is compared against. -/
theorem rs_bound_antitone (P : RSPolicy) {s t : ℕ} (h : s ≤ t) :
    (2 : ℝ) ^ (-((t : ℝ) - P.K) / 3) ≤ (2 : ℝ) ^ (-((s : ℝ) - P.K) / 3) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr h
  linarith

/-- **The tighter `synthEps`, as the artifact should bind it.**  Under an `RSPolicy`, the error
of a `ppmrot` follows from the `tSynth[e]` the instruction already declares. -/
noncomputable def synthEpsRS (P : RSPolicy) (tSynth : ℕ) : ℝ := P.eps tSynth

theorem synthEpsRS_pos (P : RSPolicy) (t : ℕ) : 0 < synthEpsRS P t := P.eps_pos t

theorem synthEpsRS_le (P : RSPolicy) (t : ℕ) :
    synthEpsRS P t ≤ (2 : ℝ) ^ (-((t : ℝ) - P.K) / 3) := P.eps_le t

/-- **And a witness that the hypothesis is satisfiable.**

An unsatisfiable hypothesis proves everything and is the highest-value vacuity in this repo.
`RSPolicy` is a bundle of assumptions, so it is worth exhibiting one inhabitant — otherwise every
theorem above is about an empty type.  This one takes the bound itself as the achieved error, which
is admissible and makes `eps_le` hold with equality. -/
noncomputable def RSPolicy.tight (K : ℝ) : RSPolicy where
  K := K
  eps := fun t => (2 : ℝ) ^ (-((t : ℝ) - K) / 3)
  eps_pos := fun _ => Real.rpow_pos_of_pos (by norm_num) _
  eps_le := fun _ => le_refl _

/-! ## §3. Why the artifact cannot carry this number — and what it claims instead

The `.qppm` files write their error budget as `within ||.|| <= (n·synthEps[j+1])`, a `GExpr`.
**`GExpr` is ℕ-valued** (`GExpr.eval : VarEnv → ArrEnv → Nat`), and `synthEps[·]` is an array
parameter that nothing in the tree binds.

**An unbound array parameter evaluates to `0`, not to an error.**  `GExpr.eval`'s `.idx` arm
returns `0` when the name is absent from the `ArrEnv`, so as the corpus stands the bound reads

      ‖·‖ ≤ 0

which is not a missing claim — it is the claim of exactness, the strongest available, and precisely
the one this whole module exists to deny.  Measured: `n·synthEps[j+1]` at `n = 5, j = 3` with no
arrays bound evaluates to `0`, and so does `totallyMadeUp[j]` — a real budget and a typo are
indistinguishable.  Same vacuity class as a free name in a gadget body elaborating to `0`.

And no ℕ-valued binding can fix it, which is why this is a language limit and not an oversight.
The theorem below is the dichotomy: for every rotation depth the corpus actually uses, a natural
number is either unsound (`0`, below the true error) or trivial (`≥ 1`, above the operator-norm
diameter of the whole problem, since `‖U − V‖ ≤ 2` for unitaries).  There is nothing in between,
because the true value lies strictly inside `(0, 1)`.

⇒ **the `within` column cannot be closed inside `GExpr`.**  It needs a real-valued clause, bound to
`synthEps` (§1) or `synthEpsRS` (§2).  Until then the four `ppmrot`-bearing files state a budget
that denotes `0`, and `scripts/lean_checks/CheckQppmSpecs.lean` checks that figure for internal consistency
with the `synthEps` resource key — which it has, and which is a different property from soundness.
-/

/-- Every depth the corpus uses is `≥ 2`, and there the truncation error is below one. -/
theorem synthEps_lt_one {k : ℕ} (hk : 2 ≤ k) : synthEps k < 1 := by
  unfold synthEps
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have h4 : (4 : ℝ) ≤ 2 ^ k := by
    calc (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    _ ≤ 2 ^ k := by
        apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
  rw [div_lt_one hpos]
  calc Real.pi < 4 := Real.pi_lt_four
  _ ≤ 2 ^ k := h4

/-- **The dichotomy: A ℕ-valued error budget is unsound or trivial.**

A natural number `m` bounds the truncation error at depth `k ≥ 2` **exactly when `m ≥ 1`**.  So the
`0` the artifact currently denotes is unsound, and the smallest sound value is `1` — per rotation,
against an operator-norm difference that never exceeds `2` in the first place.

⇒ the budget has to leave `GExpr` to say anything. -/
theorem nat_bound_unsound_or_trivial {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    synthEps k ≤ (m : ℝ) ↔ 1 ≤ m := by
  constructor
  · intro h
    by_contra hm
    push Not at hm
    have hm0 : m = 0 := by omega
    subst hm0
    have := synthEps_pos k
    simp at h
    linarith
  · intro h
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    linarith [synthEps_lt_one hk]

/-- And the unsound end is exhibited, not merely argued: `0` does not bound the error, at the
shallowest depth the corpus uses. -/
theorem zero_is_not_a_bound : ¬ (synthEps 2 ≤ (0 : ℕ)) := by
  simpa using (nat_bound_unsound_or_trivial (k := 2) (le_refl 2) 0).not.mpr (by omega)

end FormalRV.QParamSpecPPM.SynthError
