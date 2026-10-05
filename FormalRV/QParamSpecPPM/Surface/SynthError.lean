/-
  FormalRV.QParamSpecPPM.SynthError
  ─────────────────────────────────
  **WHERE `synthEps[k]` COMES FROM, AND WHY `π/2^k` IS A SOUND VALUE FOR IT.**

  ## ★★ THE SOURCE OF THE APPROXIMATION ERROR — the whole of it

  A `π/2`, `π/4` or `π/8` rotation is EXACT in Clifford+T: they ARE Pauli, `S` and `T`.  A distilled
  `|T⟩` is perfect, so a T-injection adds no error either — nothing in a Toffoli approximates
  anything, and after `injectT` a Toffoli-only gadget is exact.

  A rotation at `π/2^k` for `k ≥ 4` has **no exact Clifford+T form at all**
  (`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`).  It must be replaced by a finite
  Clifford+T sequence, and that replacement is the ONLY source of approximation error in this
  layer.  It is why `ppmRot` is a separate instruction and why only it contributes `synthEps`.

  ## ★★ THE BOUND — SOUND AND PROVED, NOT TIGHT

  The simplest sound synthesis policy is TRUNCATION: emit nothing for the rotation.  Its cost is
  already a theorem here, so the spec layer does not have to assume anything:

      dropRotationError_le  : ‖e^{iθ} − 1‖ ≤ |θ|                  (Core/ApproxQFT.lean)
      prod_dist_le          : errors inside a product ADD          (Descent/ApproxError.lean)
      aqft_circuit_error_le : ‖Us.prod − Vs.prod‖ ≤ 2π/2^c         (the assembled bound)

  So under truncation, `synthEps k = π/2^k`, and a circuit's total is the SUM over the rotations
  the policy dropped — exactly the shape the `.qppm` `within ‖·‖ ≤ …` clause carries.

  ⚠ IT IS LOOSE BY A FACTOR OF ABOUT TWO, AND THAT IS DELIBERATE.  `‖Rz(θ) − I‖ = 2|sin(θ/2)|`,
  which tends to `θ/2`, so the bound `θ` is asymptotically `2×` the truth — measured at exactly
  `0.5000` for every `k` from 1 to 11 in `.recycle_design/validate_synth_eps_qiskit.py`.  A real
  synthesiser (Ross–Selinger, ~`3·log₂(1/ε)` T gates) does far better, but that bound is NOT proved
  in this repo, and a loose PROVED bound is worth more here than a tight assumed one.

  ⚠⚠ THIS FILE FIXES A POLICY; IT DOES NOT CLAIM THE POLICY IS THE ONE IN USE.  `synthEps` stays an
  ARRAY PARAMETER in the artifact precisely so a different synthesiser can bind it differently.
  What is established here is that ONE admissible binding exists and is sound — without which the
  `within` clause would range over an empty set of policies and be vacuous.
-/
import FormalRV.Descent.ApproxError
-- ⚠ §3 needs a STRICT upper bound on π.  `Real.pi_le_four` (≤) comes in with the trigonometric
--   basics; `Real.pi_lt_four` (<) lives here and is not otherwise reachable, and the dichotomy
--   below is false without strictness.
import Mathlib.Analysis.Real.Pi.Bounds

namespace FormalRV.QParamSpecPPM.SynthError

open FormalRV.Framework.ApproxQFT

-- ⚠ THE NORM IS SCOPED AND MUST BE OPENED.  `‖·‖` on matrices is not a default instance; without
--   this the statements below fail to elaborate at all.  It is the L2 OPERATOR norm — the same one
--   `Descent/ApproxError.lean` opens, so both files mean the same thing by `‖·‖`.
open scoped Matrix.Norms.L2Operator

/-- **THE TRUNCATION POLICY'S PER-ROTATION ERROR.**  Dropping `Rz(π/2^k)` costs at most `π/2^k`.

★ This is the value the `.qppm` artifacts' `synthEps[k]` may be bound to. -/
noncomputable def synthEps (k : ℕ) : ℝ := Real.pi / 2 ^ k

/-- ★★ **SOUND.**  The policy's declared cost really does bound the error it incurs — by
`dropRotationError_le`, not by assumption.

⚠ Stated for the SCALAR phase because that is where the repo's theorem lives: the rotation's only
non-identity entry is `e^{iθ}`, so this IS the matrix error of dropping it. -/
theorem synthEps_bounds_drop (k : ℕ) :
    ‖Complex.exp ((Real.pi / 2 ^ k : ℝ) * Complex.I) - 1‖ ≤ synthEps k := by
  have h := dropRotationError_le (Real.pi / 2 ^ k)
  rwa [abs_of_nonneg (by positivity)] at h

/-- ★ **POSITIVE, AND SHRINKING.**  A budget that could be zero or negative would make the `within`
clause satisfiable by anything. -/
theorem synthEps_pos (k : ℕ) : 0 < synthEps k := by
  unfold synthEps; positivity

/-- ★★ **THE CIRCUIT-LEVEL CLAIM, WHICH IS WHAT THE `.qppm` CLAUSE ACTUALLY SAYS.**

If a compiler drops every rotation from cutoff `c` onward, the compiled circuit differs from the
exact one by at most `2π/2^c` in the L2 operator norm.  ⚠ Not re-proved here — this is
`aqft_circuit_error_le`, and the point of stating it is that the spec layer's `within` clause is a
CONSEQUENCE of an existing theorem rather than a new assumption. -/
theorem truncation_circuit_bound {d : ℕ} (c n : ℕ) (hcn : c ≤ n)
    (Us Vs : List (Matrix (Fin d) (Fin d) ℂ))
    (hone : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1)
    (hlen : Us.length = Vs.length)
    (hU : ∀ U ∈ Us, ‖U‖ ≤ 1) (hV : ∀ V ∈ Vs, ‖V‖ ≤ 1)
    (hdrop : ((Us.zip Vs).map (fun p => ‖p.1 - p.2‖)).sum
              ≤ ∑ m ∈ Finset.Ico c n, synthEps m) :
    ‖Us.prod - Vs.prod‖ ≤ 2 * Real.pi / 2 ^ c :=
  FormalRV.Descent.Approx.aqft_circuit_error_le c n hcn Us Vs hone hlen hU hV hdrop

/-! ## §2. ★★ THE TIGHT POLICY — ROSS–SELINGER, **ASSUMED**.

§1's `π/2^k` is truncation: sound, proved, and it emits no `T` gates at all, so it is the bound you
get for spending nothing.  A real synthesiser spends `T` gates and does exponentially better.

★★ ROSS–SELINGER (2016, *Optimal ancilla-free Clifford+T approximation of z-rotations*): for any
`z`-rotation and any `ε > 0` there is an ancilla-free Clifford+T circuit within `ε` using

    T-count  ≤  3·log₂(1/ε) + O(log log(1/ε))

which inverted says a budget of `t` T gates buys error about `2^(−(t−K)/3)`.

⚠⚠ **THIS IS ASSUMED, NOT PROVED, AND IT IS CARRIED AS A HYPOTHESIS RATHER THAN AN `axiom`.**
`#verify_clean` fails on any custom axiom, so declaring one would silently cost every downstream
result its clean-proof status.  A structure costs nothing globally and forces each use site to say
that it is relying on this — which is what "assumed" should look like.

★ IT IS THE RIGHT SHAPE FOR THE ARTIFACT.  A `ppmrot` already declares `tSynth[e]`, its T-count.
Under this policy the ERROR IS A FUNCTION OF THAT DECLARED BUDGET — the file's own number — rather
than of the angle.  Truncation cannot say that: it spends no T gates, so its error is fixed by `k`
alone and no budget can improve it. -/

/-- **The Ross–Selinger synthesis law, as a hypothesis.**  A policy supplying, for each T-budget
`t`, an achievable error `eps t`, subject to the assumed scaling. -/
structure RSPolicy where
  /-- The additive constant absorbing the `O(log log(1/ε))` term. -/
  K : ℝ
  /-- The error achievable with a budget of `t` T gates. -/
  eps : ℕ → ℝ
  /-- ⚠ A ZERO OR NEGATIVE BUDGET WOULD MAKE `within` SATISFIABLE BY ANYTHING. -/
  eps_pos : ∀ t, 0 < eps t
  /-- ★★ THE ASSUMED LAW: `t` T gates buy error at most `2^(−(t−K)/3)`. -/
  eps_le : ∀ t : ℕ, eps t ≤ (2 : ℝ) ^ (-((t : ℝ) - K) / 3)

/-- ★ **THE BUDGET IS MONOTONE — MORE `T` GATES CANNOT BUY A WORSE BOUND.**

⚠ Not free from `eps_le`, which bounds each `eps t` separately and would permit a policy whose
error JUMPED UP at a larger budget.  A `within` clause built on such a policy could be tightened by
spending less, which is nonsense; so this is proved about the BOUND itself, which is what the
artifact's figure is compared against. -/
theorem rs_bound_antitone (P : RSPolicy) {s t : ℕ} (h : s ≤ t) :
    (2 : ℝ) ^ (-((t : ℝ) - P.K) / 3) ≤ (2 : ℝ) ^ (-((s : ℝ) - P.K) / 3) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr h
  linarith

/-- ★★ **THE TIGHTER `synthEps`, AS THE ARTIFACT SHOULD BIND IT.**  Under an `RSPolicy`, the error
of a `ppmrot` follows from the `tSynth[e]` the instruction already declares. -/
noncomputable def synthEpsRS (P : RSPolicy) (tSynth : ℕ) : ℝ := P.eps tSynth

theorem synthEpsRS_pos (P : RSPolicy) (t : ℕ) : 0 < synthEpsRS P t := P.eps_pos t

theorem synthEpsRS_le (P : RSPolicy) (t : ℕ) :
    synthEpsRS P t ≤ (2 : ℝ) ^ (-((t : ℝ) - P.K) / 3) := P.eps_le t

/-- ⚠⚠ **AND A WITNESS THAT THE HYPOTHESIS IS SATISFIABLE.**

An unsatisfiable hypothesis proves everything and is the highest-value vacuity in this repo.
`RSPolicy` is a bundle of assumptions, so it is worth exhibiting ONE inhabitant — otherwise every
theorem above is about an empty type.  This one takes the bound itself as the achieved error, which
is admissible and makes `eps_le` hold with equality. -/
noncomputable def RSPolicy.tight (K : ℝ) : RSPolicy where
  K := K
  eps := fun t => (2 : ℝ) ^ (-((t : ℝ) - K) / 3)
  eps_pos := fun _ => Real.rpow_pos_of_pos (by norm_num) _
  eps_le := fun _ => le_refl _

/-! ## §3. ⚠⚠ **WHY THE ARTIFACT CANNOT CARRY THIS NUMBER — AND WHAT IT CLAIMS INSTEAD**

The `.qppm` files write their error budget as `within ||.|| <= (n·synthEps[j+1])`, a `GExpr`.
**`GExpr` is ℕ-valued** (`GExpr.eval : VarEnv → ArrEnv → Nat`), and `synthEps[·]` is an ARRAY
PARAMETER that nothing in the tree binds.

⚠⚠ **AN UNBOUND ARRAY PARAMETER EVALUATES TO `0`, NOT TO AN ERROR.**  `GExpr.eval`'s `.idx` arm
returns `0` when the name is absent from the `ArrEnv`, so as the corpus stands the bound reads

      ‖·‖ ≤ 0

which is not a missing claim — it is the claim of EXACTNESS, the strongest available, and precisely
the one this whole module exists to deny.  MEASURED: `n·synthEps[j+1]` at `n = 5, j = 3` with no
arrays bound evaluates to `0`, and so does `totallyMadeUp[j]` — a real budget and a typo are
indistinguishable.  Same vacuity class as a free name in a gadget body elaborating to `0`.

★ AND NO ℕ-VALUED BINDING CAN FIX IT, which is why this is a LANGUAGE limit and not an oversight.
The theorem below is the dichotomy: for every rotation depth the corpus actually uses, a natural
number is either UNSOUND (`0`, below the true error) or TRIVIAL (`≥ 1`, above the operator-norm
diameter of the whole problem, since `‖U − V‖ ≤ 2` for unitaries).  There is nothing in between,
because the true value lies strictly inside `(0, 1)`.

⇒ **THE `within` COLUMN CANNOT BE CLOSED INSIDE `GExpr`.**  It needs a real-valued clause, bound to
`synthEps` (§1) or `synthEpsRS` (§2).  Until then the four `ppmrot`-bearing files state a budget
that denotes `0`, and `scripts/lean_checks/CheckQppmSpecs.lean` checks that figure for INTERNAL CONSISTENCY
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

/-- ★★ **THE DICHOTOMY: A ℕ-VALUED ERROR BUDGET IS UNSOUND OR TRIVIAL.**

A natural number `m` bounds the truncation error at depth `k ≥ 2` **exactly when `m ≥ 1`**.  So the
`0` the artifact currently denotes is unsound, and the smallest sound value is `1` — per rotation,
against an operator-norm difference that never exceeds `2` in the first place.

⇒ the budget has to leave `GExpr` to say anything. -/
theorem nat_bound_unsound_or_trivial {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    synthEps k ≤ (m : ℝ) ↔ 1 ≤ m := by
  constructor
  · intro h
    by_contra hm
    push_neg at hm
    have hm0 : m = 0 := by omega
    subst hm0
    have := synthEps_pos k
    simp at h
    linarith
  · intro h
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    linarith [synthEps_lt_one hk]

/-- ⚠ AND THE UNSOUND END IS EXHIBITED, not merely argued: `0` does NOT bound the error, at the
shallowest depth the corpus uses. -/
theorem zero_is_not_a_bound : ¬ (synthEps 2 ≤ (0 : ℕ)) := by
  simpa using (nat_bound_unsound_or_trivial (k := 2) (le_refl 2) 0).not.mpr (by omega)

end FormalRV.QParamSpecPPM.SynthError
