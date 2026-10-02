/-
  ★★★★★★ **THE REFINED FLOOR — §3b OF THE SYSTEM-BOUNDS LANE.**

  `SystemBounds/CostBounds.lean` brackets a `CostExpr` unconditionally: `evalCeil` takes the
  per-field MAXIMUM of both arms of every `iteE`, `evalFloor` the per-field MINIMUM.  The floor
  that comes out of that is honest but nearly empty — at `Shor.prog`'s witness point it reports
  `t = 762` against a value of `35370` and a ceiling of `36546`, and at the papers' point the
  interval it spans is a factor ≈ 10⁴ wide.  A `lower ≤ upper` proved from it is `min ≤ max` and
  cannot fail; the number it carries means nothing (design §H, risk **R3**).

  This file removes that emptiness for the two `isZero` arms, under the design's NAMED arithmetic
  hypotheses (§A.5 / §H R3): `N` odd, `N > 1`, `gcd(a, N) = gcd(ainv, N) = 1`.

  ⚠ PROVENANCE OF THOSE HYPOTHESES — READ BEFORE CITING ANY THEOREM BELOW DOWNSTREAM.  Only the
  coprimality pair follows from the PARSED `requires` (its conjunct `(a·ainv) % N = 1`;
  `coprime_of_mul_mod_eq_one` in §5c derives both).  `N odd` is NOT in the parsed `requires`:
  `RequiresDecode.lean`'s `shCons_decode` (re-exported as `Parse.lean`'s `ShorPt.legalAt`) has no
  parity conjunct and admits `N = 4, a = ainv = 3` — and at that point the refined floor is NOT a
  floor (`floorR_needs_N_odd`, §5c: refined `t = 33522` against an exact `t = 23610`).  So a
  downstream theorem of the form `∀ p, p.legalAt dim → Cost.le (…evalFloorR…) (…eval…)` is FALSE;
  every consumer must carry `hodd : N % 2 = 1` EXPLICITLY (at the RSA family it is
  `two_pow_succ_add_one_odd k`), and must not describe the result as holding "under the
  artifact's own `requires`".  This is the tree's known gap (`modMulConst`'s `0 < (a·2^w) mod N`
  needs an extra hypothesis the parsed `requires` does not supply), met again at the cost layer.

  ## WHAT THIS FILE READS
  * `CostExpr` / `CostExpr.eval` — `FormalRV/Shor/Program/CostSym.lean:60,80`, the symbolic cost
    of a parsed `Circ`.
  * `Cost.le` / `Cost.min` / `readsVarNP` / `evalB` / `evalCeil` / `evalFloor` / `envLook` /
    `GExpr.eval_congr_free` — `SystemBounds/CostBounds.lean` (task W1-T2).
  * `shGadgets` / `shProgC` / `shorEnv` — the PARSE of `FormalRV/Examples/Shor/Shor.prog`
    (`Audit/Vanilla/Proof.lean:79`, `Audit/Vanilla/ProgramRow.lean:62`), reached through
    `FormalRV.Audit.Vanilla.ProgramRow`.  §5's control is a statement about that parse and about
    nothing else: delete the `prog_def`/`prog_env` binding and `floorR_not_eq_ceil_witness`
    becomes unstatable.

  ## THE IDEA IN ONE PARAGRAPH
  `Shor.prog`'s cost expression branches on exactly seven parameter predicate SHAPES (census:
  `scratchpad/design/probes/reuse-first_costexpr_census.out:3`) occurring at 18 predicate NODES in
  the parse — 2 `isZero` and 16 `testBit`.  ⚠ The SHAPE count and the NODE count are different
  numbers and neither substitutes for the other; it is the NODE census that sizes the reflection in
  §4b, and only its `isZero` half (2 nodes) matters.  The two `isZero` nodes are:

      ((a^(2^(m-1-j)) mod N)·2^w) mod N = 0
      (((N - ainv^(2^(m-1-j)) mod N) mod N)·2^w) mod N = 0

  Both are the modular-multiplier's "is this window's constant zero?" guard.  Under the design's
  named hypotheses — `N` odd, `a` and `ainv` units mod `N`, `N > 1` — the residue tested is a UNIT
  times a power of two, hence never `0`: `modexp_zero_test_false` / `modinv_zero_test_false` below.
  (Drop `N` odd and the claim fails: `3·2^w ≡ 0 (mod 4)` for `w ≥ 2`.)
  So the `else` arm is the one taken, and the floor may take it instead of the minimum of both.
  The other five predicates are `testBit` tests on data the precondition does not pin, and they
  still fall through to `Cost.min`.

  That single change moves the floor from `t = 762` to `t = 33522` at the witness (against a value
  of `35370`); both numbers are kernel-checked below.  At the papers' point the design's probe
  MEASURES the floor rising from `5.28 × 10⁸` to `1.54 × 10¹³` against a ceiling of `1.68 × 10¹³`,
  i.e. an interval ratio falling from ≈ 10⁴ to ≈ 52 (design §G.2).

  ⚠ THOSE PAPERS'-POINT NUMBERS ARE MEASURED, NOT PROVED HERE — this file evaluates nothing at RSA
  size, and `eval` is not even computable there (the guards would need `a^(2^4095) mod N`).  What
  IS proved at RSA size is the ORDERING: `shCEparse_floorR_le_eval` (§5b″) says the refined floor
  is below the exact cost at EVERY parameter point with `N` odd, `N > 1` and `a`, `ainv` units mod
  `N` — RSA included — and `floorR_le_eval_at_rsa_shaped_points` instantiates that at the
  design's RSA parameter FAMILY `N = 2^(k+1)+1, a = 2, ainv = 2^k+1` for every `k`.  A downstream
  module wanting the NUMBER at RSA must evaluate it there itself and say that it did.

  ## WHAT IS PROVED (kernel-checked; `#verify_clean` beside each headline)
  * `modexp_zero_test_false`, `modinv_zero_test_false` — the two arithmetic facts, from `N` odd,
    `N > 1` and coprimality, with NO hypothesis about `w`, `k` or the exponent.
  * `CostExpr.evalFloorR` — the refined floor, `iteE (isZero _)` resolved to its `else` arm.
  * `CostExpr.zeroTestsFalse` — the side condition under which that resolution is SOUND, stated
    exactly (every `isZero` predicate reached, at every environment the evaluation visits, is
    false), together with a Boolean checker `zeroTestsFalseB` and `zeroTestsFalse_of_B`.
  * `evalFloorR_le_eval` — ★ the refined floor is a lower bound, ∀ expression, ∀ environment,
    under that side condition.
  * `evalFloorR_congr` — environment-agreement transport, the same shape as `evalB_congr_NP`.
  * `CostExpr.guardsAreUnitWindows` (§4b) — the SYNTACTIC check that every `isZero` node of an
    expression is one of the artifact's two guard trees and that no binder shadows `N`/`a`/`ainv`;
    `shCEparse_guardsAreUnitWindows` decides it on the parse.
  * `zeroTestsFalse_of_unitWindowGuards` — ★ the reflection: that syntactic check plus §1's
    arithmetic DISCHARGES the side condition, at SYMBOLIC parameters.
  * `shCEparse_zeroTestsFalse_symbolic` / `shCEparse_floorR_le_eval` — ★★ hence the refined floor
    is a lower bound on the PARSE at every `shorEnv m bits N a ainv rec` with `N` odd, `N > 1` and
    `a`, `ainv` units mod `N`.  This is what design §B.3 R3 needs and what makes §G.2's RSA
    ORDERING a theorem rather than a measurement (the RSA NUMBERS stay measured, see above).
  * `evalFloor_le_evalFloorR` — the refined floor is never below the unconditional one, with NO
    side condition; so `[evalFloorR, evalCeil] ⊆ [evalFloor, evalCeil]` wherever the former is a
    bracket at all.
  * `coprime_of_mul_mod_eq_one` — the coprimality pair from the PARSED conjunct `(a·ainv) % N = 1`,
    so a consumer need not restate coprimality in ℕ.
  * `floorR_not_eq_ceil_witness` — CTRL-9, ON THE PARSE.

  ## ⚠ ONE DEVIATION FROM THE DESIGN'S SPELLING — AND WHY IT IS A CORRECTION
  Design §A.5 writes the soundness theorem as

      evalFloorR_le_eval (e) (p : ShorPt) (hodd) (hcop) (hcop') : Cost.le (e.evalFloorR p.env []) (e.eval p.env [])

  quantified over ALL `e : CostExpr`.  That statement is FALSE: take
  `e = iteE (isZero (lit 0)) (lit {}) (lit {t := 5})`.  Its predicate is `0 = 0`, `eval` takes the
  `{}` arm, `evalFloorR` takes the `{t := 5}` arm, and `5 ≤ 0` fails — at every `ShorPt`, however
  odd and coprime.  `p`'s hypotheses cannot help, because nothing ties `e` to `p`.  The refutation
  is `evalFloorR_needs_the_side_condition` in §5, a kernel-checked `decide`.

  The theorem is therefore stated with the side condition it actually needs, `e.zeroTestsFalse`,
  and the ShorPt-shaped hypotheses appear where they belong — in `modexp_zero_test_false` /
  `modinv_zero_test_false`, the lemmas that DISCHARGE that side condition for `Shor.prog`'s two
  `isZero` predicates.  Nothing is weakened: `zeroTestsFalse` is exactly the fact the design's
  prose argues ("the `else` branch is taken"), made a hypothesis instead of left implicit.

  ## ANTI-VACUITY CONTROLS CARRIED HERE (design §H)
  * **CTRL-9** `floorR_not_eq_ceil_witness` — on the PARSE: the refined floor is STRICTLY below the
    ceiling at the witness (33522 < 36546).  A floor that had silently collapsed onto the ceiling
    (`Cost.min` degenerating, or `evalFloorR` accidentally becoming `evalCeil`) would be a green
    build carrying a fake two-sided bracket; this refuses it.  ⚠ IT IS A ONE-COLUMN CLAIM: strict on
    `t` (33522 < 36546), `toff` (4788 < 5220) and `cliff` (10398 < 10542), but on `rot` and `meas`
    the refined floor EQUALS the ceiling at the witness (20742 and 4) because those two columns
    carry no branch dependence at all — there the bracket is EXACT, not degenerate.  Do not cite
    CTRL-9 as "the interval is non-trivial in every column".
  * `floorR_strictly_above_unconditional_floor_witness` — the other degeneracy: if the `isZero`
    resolution silently did nothing, `evalFloorR` would equal `evalFloor` (762) and this file would
    have bought nothing.  33522 > 762 refuses that.
  * `shCEparse_zeroTestsFalse_witness` — the side condition of the headline is INHABITED at the
    parse's own witness point, so `floorR_le_eval_at_witness` is not a statement about an
    unsatisfiable hypothesis.
  * `floorR_lt_ceil_second_point` / `shCEparse_zeroTestsFalse_second_point` — both of those at a
    SECOND parameter point (`N = 15, a = 2, ainv = 8, m = 3`), so neither is a coincidence of the
    witness's particular numbers.
  * `evalFloorR_needs_the_side_condition` — the negative control: WITHOUT `zeroTestsFalse` the
    headline is false, so the hypothesis is doing work.
  * `floorR_needs_N_odd` — the OTHER negative control, ON THE PARSE: at `N = 4, a = ainv = 3`
    (a point the parsed `requires` ADMITS — every conjunct of `legalAt 27` holds there, restated
    beside it as `evenLegalEnv_meets_the_parsed_requires_arithmetic`) the refined floor is NOT
    below the exact cost.  So `hodd` is doing work and cannot be replaced by `legalAt`.
  * `modexp_zero_test_false_is_not_vacuous` — the arithmetic lemma's hypotheses are inhabited
    (N = 3, a = 2), and it FAILS at N = 1 (`modexp_zero_test_needs_N_gt_one`).
  * `floorR_le_eval_at_witness_via_symbolic` — the §5b″ reflection, specialised back to the
    witness, delivers the SAME `Cost.le` the `decide` route delivers; so the ∀-theorem's
    hypotheses are satisfiable and it did not quietly prove something weaker.
  * `zeroGuardProbe_is_refused_by_the_shape_check` — the syntactic check does not accept
    everything: it refuses the very expression §5c proves the refined floor is NOT a floor for.
  * `shadowingSumProbe_is_refused` / `shadowingSumProbe_passes_the_shape_half` — the shadowing
    conjunct of that check is LIVE: a probe whose guard tree is right but whose `sum` binder
    rebinds `N` passes the shape half and is still refused.

  ## ⚠ WHY THIS IS A SEPARATE FILE FROM `Parse.lean`
  Design row W2-T11 makes `SystemBounds/Parse.lean` import `CostBounds` (and this file) to state
  the ceiling/floor pins `shCE_ceil_witness` / `shCE_floorR_witness`.  A back-import from here to
  `Parse` would be an import CYCLE, so §5 rebinds the cost handle under its own name
  (`shCEparse`) from the same `prog_def`/`prog_env`.  `shCEparse` is DEFEQ to `Parse.shCE` — same
  expression, character for character — so a downstream `rfl` moves any pin between them.

  ## HOW TO VERIFY
      LEAN_NUM_THREADS=1 lake build FormalRV.Audit.Vanilla.SystemBounds.FloorR
  Expect exit 0 and `✓ … ACCEPTS` for every `#verify_clean` below.  `set_option maxRecDepth 100000`
  is required in §5: the `decide`s run the parser's output through the kernel.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import Mathlib.Data.Nat.GCD.Basic
import FormalRV.Audit.Vanilla.Resource.Logical.SystemBounds.CostBounds
import FormalRV.Audit.Vanilla.Semantic.Composition.ProgramRow

/-! ## §1. THE ARITHMETIC — why the artifact's two `isZero` guards are false

Every lemma here is about ℕ alone.  Together they say: a unit mod `N` times a power of two is
never `≡ 0 (mod N)` when `N` is odd and `N > 1` — which is exactly the shape of both `isZero`
predicates the census found in `Shor.prog`'s cost expression. -/

namespace FormalRV.Audit.Vanilla.SystemBounds

/-- **`2` is a unit mod an odd modulus.**  Proved from `N % 2 = 1` by one step of `Nat.gcd_rec`
    rather than through `Odd`, so the hypothesis is literally the artifact's parity condition. -/
theorem two_coprime_of_odd (N : Nat) (hodd : N % 2 = 1) : Nat.Coprime 2 N := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec, hodd]
  decide

/-- **Reducing a unit mod `N` keeps it a unit.**  `Nat.gcd_rec N x : gcd N x = gcd (x % N) N`. -/
theorem coprime_mod_left (x N : Nat) (hcop : Nat.Coprime x N) : Nat.Coprime (x % N) N := by
  unfold Nat.Coprime at *
  rw [← Nat.gcd_rec N x, Nat.gcd_comm]
  exact hcop

/-- **A modulus that divides one of its own units is `1`.**  This is the step that turns "the
    residue is a unit" into "the residue is not `0` mod `N`". -/
theorem eq_one_of_coprime_dvd (p N : Nat) (hcop : Nat.Coprime p N) (hdvd : N ∣ p) : N = 1 := by
  have hgcd : N ∣ Nat.gcd p N := Nat.dvd_gcd hdvd (Nat.dvd_refl N)
  rw [hcop] at hgcd
  exact Nat.eq_one_of_dvd_one hgcd

/-- **Negating a unit mod `N` keeps it a unit** — `gcd (N − c) N = gcd c N`, because any common
    divisor of `N − c` and `N` divides `N − (N − c) = c`.  This is what the `ainv` guard needs:
    the artifact writes the modular inverse's window constant as `(N − ainv^… mod N) mod N`. -/
theorem coprime_sub_of_coprime (c N : Nat) (hle : c ≤ N) (hcop : Nat.Coprime c N) :
    Nat.Coprime (N - c) N := by
  unfold Nat.Coprime at *
  have hdvdSub : Nat.gcd (N - c) N ∣ (N - c) := Nat.gcd_dvd_left _ _
  have hdvdN : Nat.gcd (N - c) N ∣ N := Nat.gcd_dvd_right _ _
  have hdvdC : Nat.gcd (N - c) N ∣ c := by
    have hdvdBack : Nat.gcd (N - c) N ∣ N - (N - c) := Nat.dvd_sub hdvdN hdvdSub
    have hback : N - (N - c) = c := by omega
    rwa [hback] at hdvdBack
  have hdvdGcd : Nat.gcd (N - c) N ∣ Nat.gcd c N := Nat.dvd_gcd hdvdC hdvdN
  rw [hcop] at hdvdGcd
  exact Nat.eq_one_of_dvd_one hdvdGcd

/-- **THE SHARED CORE.**  A unit `z` mod an odd `N > 1`, shifted by any power of two, is never
    `≡ 0`.  The power of two is the artifact's window shift `2^w`; `N` odd is what makes it a
    unit, and `N > 1` is what makes "is a unit" incompatible with "is divisible by `N`". -/
theorem coprime_shift_mod_ne_zero {z N w : Nat} (hN : 1 < N) (hodd : N % 2 = 1)
    (hcop : Nat.Coprime z N) : (z * 2 ^ w) % N ≠ 0 := by
  intro hzero
  have hdvd : N ∣ z * 2 ^ w := Nat.dvd_of_mod_eq_zero hzero
  have hcopTwo : Nat.Coprime (2 ^ w) N := (two_coprime_of_odd N hodd).pow_left _
  have hcopProd : Nat.Coprime (z * 2 ^ w) N := Nat.Coprime.mul_left hcop hcopTwo
  have hone := eq_one_of_coprime_dvd _ _ hcopProd hdvd
  omega

/-- **★ THE FIRST GUARD IS FALSE.**  `Shor.prog`'s modular multiplier branches on
    `((a^(2^(m-1-j)) mod N)·2^w) mod N = 0` (census shape 1).  Under the design's named hypotheses
    — `N` odd, `N > 1`, `gcd(a, N) = 1` — that test is FALSE for every exponent and every window,
    so the `else` arm is the one `eval` takes and the refined floor may take it too.  ⚠ `N` odd is
    NOT supplied by the parsed `requires` (header); only the coprimality is.

    Note what is NOT assumed: nothing about `w` (`w = 0` is fine), nothing about the exponent
    `2^k`, and nothing about `a < N`. -/
theorem modexp_zero_test_false {x N k w : Nat} (hN : 1 < N) (hodd : N % 2 = 1)
    (hcop : Nat.Coprime x N) : ((x ^ (2 ^ k) % N) * 2 ^ w) % N ≠ 0 :=
  coprime_shift_mod_ne_zero hN hodd (coprime_mod_left _ _ (hcop.pow_left _))

/-- **★ THE SECOND GUARD IS FALSE.**  Census shape 5:
    `(((N - ainv^(2^(m-1-j)) mod N) mod N)·2^w) mod N = 0` — the uncompute half of the modular
    multiplier, which writes its window constant as the additive inverse of a power of `ainv`.
    Same hypotheses, with `ainv` in place of `a`. -/
theorem modinv_zero_test_false {y N k w : Nat} (hN : 1 < N) (hodd : N % 2 = 1)
    (hcop : Nat.Coprime y N) : (((N - (y ^ (2 ^ k) % N)) % N) * 2 ^ w) % N ≠ 0 := by
  refine coprime_shift_mod_ne_zero hN hodd (coprime_mod_left _ _ ?_)
  refine coprime_sub_of_coprime _ _ (Nat.le_of_lt (Nat.mod_lt _ (by omega))) ?_
  exact coprime_mod_left _ _ (hcop.pow_left _)

end FormalRV.Audit.Vanilla.SystemBounds

/-! ## §2-§4. The refined floor itself

Declared in the namespace of the type it extends, as `CostBounds` does. -/

namespace FormalRV.Shor.Program.GateLang

/-! ### §2. The predicate-level pieces

`evalFloorR` differs from `evalFloor` at ONE node shape.  Rather than write an `iteE` case with
overlapping patterns (whose equation lemmas are awkward to `simp` with), the difference is
isolated in two total functions on `GPred`. -/

/-- **THE REFINED `iteE` COMBINATOR.**  An `isZero` branch is resolved to its `else` arm; every
    other predicate falls through to the per-field minimum, exactly as `evalFloor` does. -/
def GPred.floorCombine (p : GPred) (costThen costElse : Cost) : Cost :=
  match p with
  | .isZero _ => costElse
  | _         => Cost.min costThen costElse

/-- **THE SIDE CONDITION, AT ONE PREDICATE.**  `isZero e` must actually be false here; a
    `testBit`/`nonzero` predicate demands nothing, because `floorCombine` takes the minimum of both
    arms for those and the minimum is below whichever arm is chosen. -/
def GPred.zeroTestFalse (env : VarEnv) (aenv : ArrEnv) (p : GPred) : Prop :=
  match p with
  | .isZero e => e.eval env aenv ≠ 0
  | _         => True

/-- The Boolean checker for `zeroTestFalse` — so the side condition is `decide`-able at a concrete
    parameter point (§5 uses it on the parse at the artifact's own witness). -/
def GPred.zeroTestFalseB (env : VarEnv) (aenv : ArrEnv) (p : GPred) : Bool :=
  match p with
  | .isZero e => e.eval env aenv != 0
  | _         => true

theorem GPred.zeroTestFalse_of_B {env : VarEnv} {aenv : ArrEnv} {p : GPred}
    (h : p.zeroTestFalseB env aenv = true) : p.zeroTestFalse env aenv := by
  cases p with
  | isZero e =>
      simp only [GPred.zeroTestFalseB, bne_iff_ne, ne_eq] at h
      exact h
  | testBit c n => trivial
  | nonzero e => trivial

/-- **The refined combinator is below the `else` arm — UNCONDITIONALLY.**  For `isZero` it IS the
    `else` arm; for the others it is the minimum. -/
theorem GPred.floorCombine_le_else (p : GPred) (costThen costElse : Cost) :
    Cost.le (p.floorCombine costThen costElse) costElse := by
  cases p <;> simp only [GPred.floorCombine] <;>
    first
      | exact Cost.le_refl _
      | exact Cost.min_le_right _ _

/-- **The refined combinator is below the `then` arm — WHEN THE SIDE CONDITION HOLDS.**  For a
    `testBit`/`nonzero` predicate this is `Cost.min_le_left`.  For `isZero` the combinator returns
    the `else` arm, which need NOT be below the `then` arm — but the side condition says the
    predicate is false, so `eval` never takes the `then` arm and the case is vacuous.  That
    vacuity is the whole content of the refinement. -/
theorem GPred.floorCombine_le_then (p : GPred) (env : VarEnv) (aenv : ArrEnv)
    (hside : p.zeroTestFalse env aenv) (htrue : p.eval env aenv = true)
    (costThen costElse : Cost) : Cost.le (p.floorCombine costThen costElse) costThen := by
  cases p with
  | isZero e =>
      exfalso
      simp only [GPred.eval, beq_iff_eq] at htrue
      exact hside htrue
  | testBit c n => exact Cost.min_le_left _ _
  | nonzero e => exact Cost.min_le_left _ _

/-! ### §2a. The evaluator and its side condition -/

/-- **★ THE REFINED FLOOR.**  `CostExpr.eval` with the two environment-dependent decisions of
    `evalB` replaced as follows:

    * `iteE p a b ↦ p.floorCombine (…a) (…b)` — the `isZero` arms are RESOLVED (`else`), the
      `testBit`/`nonzero` arms are still the per-field minimum;
    * `sum`/`sumDown` whose body does not read the binder collapses to `Cost.scale` — the same
      EQUALITY `evalB` uses (`evalFloorR_congr` is the proof), and the reason a papers'-point
      number is computable at all.

    `rzAt`/`crzAt` evaluate exactly, as in `eval`. -/
def CostExpr.evalFloorR (env : VarEnv) (aenv : ArrEnv) : CostExpr → Cost
  | .lit c        => c
  | .add a b      => a.evalFloorR env aenv + b.evalFloorR env aenv
  | .rzAt k       => rzCost (k.eval env aenv)
  | .crzAt k      => crzCost (k.eval env aenv)
  | .iteE p a b   => p.floorCombine (a.evalFloorR env aenv) (b.evalFloorR env aenv)
  | .sum v lo hi b =>
      if b.readsVarNP v then
        (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => acc + b.evalFloorR ((v, lo.eval env aenv + k) :: env) aenv) {}
      else
        Cost.scale (hi.eval env aenv - lo.eval env aenv)
          (b.evalFloorR ((v, lo.eval env aenv) :: env) aenv)
  | .sumDown v hi b =>
      if b.readsVarNP v then
        ((List.range (hi.eval env aenv)).reverse).foldl
          (fun acc k => acc + b.evalFloorR ((v, k) :: env) aenv) {}
      else
        Cost.scale (hi.eval env aenv) (b.evalFloorR ((v, 0) :: env) aenv)

/-- **★ THE SIDE CONDITION `evalFloorR` NEEDS.**  Every `isZero` predicate REACHED by the
    evaluation is false — at the environment where it is reached, which under a `sum` means at
    every one of the `hi − lo` binder values the fold visits.

    The bound `k < hi − lo` is deliberate: the fold only ever visits those, and quantifying over
    all `k : ℕ` would be a strictly stronger hypothesis than the theorem needs. -/
def CostExpr.zeroTestsFalse (env : VarEnv) (aenv : ArrEnv) : CostExpr → Prop
  | .lit _        => True
  | .add a b      => a.zeroTestsFalse env aenv ∧ b.zeroTestsFalse env aenv
  | .rzAt _       => True
  | .crzAt _      => True
  | .iteE p a b   => p.zeroTestFalse env aenv ∧ a.zeroTestsFalse env aenv ∧ b.zeroTestsFalse env aenv
  | .sum v lo hi b =>
      ∀ k, k < hi.eval env aenv - lo.eval env aenv →
        b.zeroTestsFalse ((v, lo.eval env aenv + k) :: env) aenv
  | .sumDown v hi b =>
      ∀ k, k < hi.eval env aenv → b.zeroTestsFalse ((v, k) :: env) aenv

/-- The Boolean checker for `zeroTestsFalse`.  At a CONCRETE parameter point this is a `decide`,
    which is how §5 inhabits the side condition on the parse.  At the papers' point it is not
    computable (the ranges are 4096 wide); there the `Prop` form is discharged from
    `modexp_zero_test_false` / `modinv_zero_test_false` instead. -/
def CostExpr.zeroTestsFalseB (env : VarEnv) (aenv : ArrEnv) : CostExpr → Bool
  | .lit _        => true
  | .add a b      => a.zeroTestsFalseB env aenv && b.zeroTestsFalseB env aenv
  | .rzAt _       => true
  | .crzAt _      => true
  | .iteE p a b   => p.zeroTestFalseB env aenv && a.zeroTestsFalseB env aenv
                        && b.zeroTestsFalseB env aenv
  | .sum v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).all
        (fun k => b.zeroTestsFalseB ((v, lo.eval env aenv + k) :: env) aenv)
  | .sumDown v hi b =>
      (List.range (hi.eval env aenv)).all (fun k => b.zeroTestsFalseB ((v, k) :: env) aenv)

/-- The checker is sound for the side condition. -/
theorem zeroTestsFalse_of_B :
    ∀ (e : CostExpr) (env : VarEnv) (aenv : ArrEnv),
      e.zeroTestsFalseB env aenv = true → e.zeroTestsFalse env aenv := by
  intro e
  induction e with
  | lit c => intro _ _ _; trivial
  | rzAt k => intro _ _ _; trivial
  | crzAt k => intro _ _ _; trivial
  | add a b iha ihb =>
      intro env aenv h
      simp only [CostExpr.zeroTestsFalseB, Bool.and_eq_true] at h
      exact ⟨iha env aenv h.1, ihb env aenv h.2⟩
  | iteE p a b iha ihb =>
      intro env aenv h
      simp only [CostExpr.zeroTestsFalseB, Bool.and_eq_true] at h
      exact ⟨GPred.zeroTestFalse_of_B h.1.1, iha env aenv h.1.2, ihb env aenv h.2⟩
  | sum v lo hi b ih =>
      intro env aenv h
      simp only [CostExpr.zeroTestsFalseB, List.all_eq_true, List.mem_range] at h
      intro k hk
      exact ih _ _ (h k hk)
  | sumDown v hi b ih =>
      intro env aenv h
      simp only [CostExpr.zeroTestsFalseB, List.all_eq_true, List.mem_range] at h
      intro k hk
      exact ih _ _ (h k hk)

/-! ### §3. Fold lemmas restricted to the list's own members

`CostBounds`'s `foldl_add_le` / `scale_le_foldl_add` quantify their pointwise hypothesis over ALL
`k : ℕ`.  The refined floor cannot: `zeroTestsFalse` only promises the `isZero` facts at the
binder values the fold actually visits (`k < hi − lo`).  These two are the same inductions with
the hypothesis restricted to `k ∈ l`. -/

private theorem costExtR {a b : Cost} (ht : a.t = b.t) (hto : a.toff = b.toff)
    (hc : a.cliff = b.cliff) (hr : a.rot = b.rot) (hm : a.meas = b.meas) : a = b := by
  cases a; cases b; simp_all

@[simp] private theorem costAddT (a b : Cost) : (a + b).t = a.t + b.t := rfl
@[simp] private theorem costAddToff (a b : Cost) : (a + b).toff = a.toff + b.toff := rfl
@[simp] private theorem costAddCliff (a b : Cost) : (a + b).cliff = a.cliff + b.cliff := rfl
@[simp] private theorem costAddRot (a b : Cost) : (a + b).rot = a.rot + b.rot := rfl
@[simp] private theorem costAddMeas (a b : Cost) : (a + b).meas = a.meas + b.meas := rfl

private theorem costEmptyAdd (c : Cost) : ({} : Cost) + c = c := by
  refine costExtR ?_ ?_ ?_ ?_ ?_ <;> simp

private theorem costAddEmpty (c : Cost) : c + ({} : Cost) = c := by
  refine costExtR ?_ ?_ ?_ ?_ ?_ <;> simp

private theorem costScaleZero (c : Cost) : Cost.scale 0 c = ({} : Cost) := by
  refine costExtR ?_ ?_ ?_ ?_ ?_ <;> simp [Cost.scale]

private theorem costScaleSucc (n : Nat) (c : Cost) :
    Cost.scale (n + 1) c = Cost.scale n c + c := by
  refine costExtR ?_ ?_ ?_ ?_ ?_ <;> simp [Cost.scale, Nat.succ_mul]

/-- Two accumulating folds over the same list stay ordered when the summands are ordered AT THE
    LIST'S OWN MEMBERS.  (`CostBounds.foldl_add_le` asks for all `k : ℕ`.) -/
theorem foldl_add_le_mem (f g : Nat → Cost) :
    ∀ (l : List Nat), (∀ k ∈ l, Cost.le (f k) (g k)) →
      ∀ (seed1 seed2 : Cost), Cost.le seed1 seed2 →
        Cost.le (l.foldl (fun acc k => acc + f k) seed1)
                (l.foldl (fun acc k => acc + g k) seed2) := by
  intro l
  induction l with
  | nil => intro _ seed1 seed2 h; simpa using h
  | cons k ks ih =>
      intro hmem seed1 seed2 h
      simp only [List.foldl_cons]
      exact ih (fun j hj => hmem j (List.mem_cons_of_mem _ hj)) _ _
        (Cost.add_le_add h (hmem k (List.mem_cons_self)))

/-- A fold whose every summand — at the list's own members — is above `c` is above
    `seed + |l| · c`.  (`CostBounds.scale_le_foldl_add` asks for all `k : ℕ`.) -/
theorem scale_le_foldl_add_mem (f : Nat → Cost) (c : Cost) :
    ∀ (l : List Nat), (∀ k ∈ l, Cost.le c (f k)) →
      ∀ (seed : Cost), Cost.le (seed + Cost.scale l.length c)
                               (l.foldl (fun acc k => acc + f k) seed) := by
  intro l
  induction l with
  | nil =>
      intro _ seed
      simp only [List.foldl_nil, List.length_nil, costScaleZero, costAddEmpty]
      exact Cost.le_refl _
  | cons k ks ih =>
      intro hmem seed
      simp only [List.foldl_cons, List.length_cons]
      refine Cost.le_trans ?_ (ih (fun j hj => hmem j (List.mem_cons_of_mem _ hj)) (seed + f k))
      rw [costScaleSucc]
      have hk := hmem k (List.mem_cons_self)
      revert hk
      generalize Cost.scale ks.length c = S
      intro hk
      obtain ⟨h1, h2, h3, h4, h5⟩ := hk
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [costAddT, costAddToff, costAddCliff,
        costAddRot, costAddMeas] <;> omega

private theorem foldlCostCongrR (f g : Nat → Cost) (h : ∀ k, f k = g k) :
    ∀ (l : List Nat) (seed : Cost),
      l.foldl (fun acc k => acc + f k) seed = l.foldl (fun acc k => acc + g k) seed := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons k ks ih =>
      intro seed
      simp only [List.foldl_cons, h k]
      exact ih (seed + g k)

/-! ### §3a. Congruence -/

/-- **ENVIRONMENT-AGREEMENT TRANSPORT FOR THE REFINED FLOOR.**  Same shape as
    `CostBounds.evalB_congr_NP`, and needed for the same reason: the `Cost.scale` collapse in the
    `sum` case is only an equality because the body is invariant under a binder it does not read
    OUTSIDE a predicate.

    `evalFloorR` reads a predicate's SHAPE (is it an `isZero`?) but never its VALUE, so like
    `evalB` it is invariant under a strictly larger class of environment changes than
    `CostExpr.eval` — `readsVarNP` (which ignores predicate positions) is the right hypothesis. -/
theorem evalFloorR_congr (aenv : ArrEnv) :
    ∀ (ce : CostExpr) (env1 env2 : VarEnv),
      (∀ s, ce.readsVarNP s = true → envLook env1 s = envLook env2 s) →
      ce.evalFloorR env1 aenv = ce.evalFloorR env2 aenv := by
  intro ce
  induction ce with
  | lit c => intro _ _ _; rfl
  | add a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, a.readsVarNP s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or])
      have hb : ∀ s, b.readsVarNP s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.or_true])
      simp only [CostExpr.evalFloorR, iha env1 env2 ha, ihb env1 env2 hb]
  | rzAt k =>
      intro env1 env2 h
      have hk : ∀ s, (k.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simpa [CostExpr.readsVarNP] using hs)
      simp only [CostExpr.evalFloorR, GExpr.eval_congr_free aenv k env1 env2 hk]
  | crzAt k =>
      intro env1 env2 h
      have hk : ∀ s, (k.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simpa [CostExpr.readsVarNP] using hs)
      simp only [CostExpr.evalFloorR, GExpr.eval_congr_free aenv k env1 env2 hk]
  | iteE p a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, a.readsVarNP s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or])
      have hb : ∀ s, b.readsVarNP s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.or_true])
      simp only [CostExpr.evalFloorR, iha env1 env2 ha, ihb env1 env2 hb]
  | sum w lo hi b ih =>
      intro env1 env2 h
      have hlo : ∀ s, (lo.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or])
      have hhi : ∀ s, (hi.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or, Bool.or_true])
      have hlo' := GExpr.eval_congr_free aenv lo env1 env2 hlo
      have hhi' := GExpr.eval_congr_free aenv hi env1 env2 hhi
      have hunder : ∀ (x : Nat), b.evalFloorR ((w, x) :: env1) aenv
          = b.evalFloorR ((w, x) :: env2) aenv := by
        intro x
        refine ih _ _ ?_
        intro s hs
        by_cases hws : w = s
        · subst hws; simp [envLook_cons_self]
        · rw [envLook_cons_ne _ _ hws, envLook_cons_ne _ _ hws]
          exact h s (by
            simp only [CostExpr.readsVarNP]
            have hne : (w != s) = true := by simp [bne_iff_ne, hws]
            simp only [hne, hs, Bool.and_self, Bool.or_true])
      simp only [CostExpr.evalFloorR, hlo', hhi']
      by_cases hread : b.readsVarNP w = true
      · simp only [if_pos hread]
        exact foldlCostCongrR _ _ (fun k => hunder _) _ _
      · simp only [if_neg hread]
        rw [hunder]
  | sumDown w hi b ih =>
      intro env1 env2 h
      have hhi : ∀ s, (hi.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or])
      have hhi' := GExpr.eval_congr_free aenv hi env1 env2 hhi
      have hunder : ∀ (x : Nat), b.evalFloorR ((w, x) :: env1) aenv
          = b.evalFloorR ((w, x) :: env2) aenv := by
        intro x
        refine ih _ _ ?_
        intro s hs
        by_cases hws : w = s
        · subst hws; simp [envLook_cons_self]
        · rw [envLook_cons_ne _ _ hws, envLook_cons_ne _ _ hws]
          exact h s (by
            simp only [CostExpr.readsVarNP]
            have hne : (w != s) = true := by simp [bne_iff_ne, hws]
            simp only [hne, hs, Bool.and_self, Bool.or_true])
      simp only [CostExpr.evalFloorR, hhi']
      by_cases hread : b.readsVarNP w = true
      · simp only [if_pos hread]
        exact foldlCostCongrR _ _ (fun k => hunder _) _ _
      · simp only [if_neg hread]
        rw [hunder]

/-! ### §4. The headline: the refined floor really is a floor -/

/-- **★ THE REFINED FLOOR IS A LOWER BOUND — ∀ expression, ∀ environment, under the side
    condition.**

    The `iteE` case is the whole point.  When the predicate is TRUE, `eval` takes the `then` arm
    and `GPred.floorCombine_le_then` applies — vacuously for an `isZero` predicate, because
    `zeroTestsFalse` says that predicate is false.  When the predicate is FALSE, `eval` takes the
    `else` arm and `GPred.floorCombine_le_else` applies unconditionally, INCLUDING for `isZero`,
    where the combinator IS the `else` arm and the inequality is an equality.  That is where the
    refinement's extra tightness comes from: no `Cost.min` is taken at those nodes at all.

    The `sum` cases are `CostBounds`'s, with the fold hypothesis restricted to the binder values
    the fold visits (`foldl_add_le_mem` / `scale_le_foldl_add_mem`) — `zeroTestsFalse` promises
    nothing outside them. -/
theorem evalFloorR_le_eval :
    ∀ (e : CostExpr) (env : VarEnv) (aenv : ArrEnv),
      e.zeroTestsFalse env aenv → Cost.le (e.evalFloorR env aenv) (e.eval env aenv) := by
  intro e
  induction e with
  | lit c => intro _ _ _; exact Cost.le_refl _
  | rzAt k => intro _ _ _; exact Cost.le_refl _
  | crzAt k => intro _ _ _; exact Cost.le_refl _
  | add a b iha ihb =>
      intro env aenv hside
      simp only [CostExpr.eval, CostExpr.evalFloorR]
      exact Cost.add_le_add (iha env aenv hside.1) (ihb env aenv hside.2)
  | iteE p a b iha ihb =>
      intro env aenv hside
      obtain ⟨hp, hsa, hsb⟩ := hside
      simp only [CostExpr.eval, CostExpr.evalFloorR]
      by_cases htrue : p.eval env aenv = true
      · simp only [htrue, reduceIte]
        exact Cost.le_trans (GPred.floorCombine_le_then p env aenv hp htrue _ _)
          (iha env aenv hsa)
      · simp only [Bool.not_eq_true] at htrue
        simp only [htrue]
        exact Cost.le_trans (GPred.floorCombine_le_else p _ _) (ihb env aenv hsb)
  | sum v lo hi b ih =>
      intro env aenv hside
      simp only [CostExpr.eval, CostExpr.evalFloorR]
      by_cases hread : b.readsVarNP v = true
      · simp only [if_pos hread]
        refine foldl_add_le_mem _ _ _ ?_ _ _ (Cost.le_refl _)
        intro k hk
        exact ih _ _ (hside k (List.mem_range.mp hk))
      · simp only [if_neg hread]
        have hpoint : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
            Cost.le (b.evalFloorR ((v, lo.eval env aenv) :: env) aenv)
                    (b.eval ((v, lo.eval env aenv + k) :: env) aenv) := by
          intro k hk
          refine Cost.le_trans ?_ (ih _ _ (hside k (List.mem_range.mp hk)))
          refine Cost.le_of_eq (evalFloorR_congr aenv b _ _ ?_)
          intro s hs
          by_cases hvs : v = s
          · subst hvs; exact absurd hs hread
          · rw [envLook_cons_ne _ _ hvs, envLook_cons_ne _ _ hvs]
        have hfold := scale_le_foldl_add_mem _ _ _ hpoint ({} : Cost)
        simpa [costEmptyAdd] using hfold
  | sumDown v hi b ih =>
      intro env aenv hside
      simp only [CostExpr.eval, CostExpr.evalFloorR]
      by_cases hread : b.readsVarNP v = true
      · simp only [if_pos hread]
        refine foldl_add_le_mem _ _ _ ?_ _ _ (Cost.le_refl _)
        intro k hk
        exact ih _ _ (hside k (List.mem_range.mp (List.mem_reverse.mp hk)))
      · simp only [if_neg hread]
        have hpoint : ∀ k ∈ (List.range (hi.eval env aenv)).reverse,
            Cost.le (b.evalFloorR ((v, 0) :: env) aenv) (b.eval ((v, k) :: env) aenv) := by
          intro k hk
          refine Cost.le_trans ?_ (ih _ _ (hside k (List.mem_range.mp (List.mem_reverse.mp hk))))
          refine Cost.le_of_eq (evalFloorR_congr aenv b _ _ ?_)
          intro s hs
          by_cases hvs : v = s
          · subst hvs; exact absurd hs hread
          · rw [envLook_cons_ne _ _ hvs, envLook_cons_ne _ _ hvs]
        have hfold := scale_le_foldl_add_mem _ _ _ hpoint ({} : Cost)
        simpa [costEmptyAdd] using hfold

#verify_clean FormalRV.Shor.Program.GateLang.evalFloorR_le_eval
#verify_clean FormalRV.Shor.Program.GateLang.evalFloorR_congr
#verify_clean FormalRV.Shor.Program.GateLang.zeroTestsFalse_of_B

/-- Per-field monotonicity of `Cost.min` — the `testBit`/`nonzero` case of the containment
    theorem below. -/
theorem Cost.min_le_min {a b c d : Cost} (hac : Cost.le a c) (hbd : Cost.le b d) :
    Cost.le (Cost.min a b) (Cost.min c d) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hac
  obtain ⟨g1, g2, g3, g4, g5⟩ := hbd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Cost.min] <;> refine Nat.le_min.mpr ⟨?_, ?_⟩ <;>
    first
      | exact Nat.le_trans (Nat.min_le_left _ _) ‹_›
      | exact Nat.le_trans (Nat.min_le_right _ _) ‹_›

/-- Per-field monotonicity of `Cost.scale` — the collapsed `sum` case of the containment theorem
    below. -/
theorem Cost.scale_le_scale (n : Nat) {a b : Cost} (hab : Cost.le a b) :
    Cost.le (Cost.scale n a) (Cost.scale n b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Cost.scale] <;>
    first
      | exact Nat.mul_le_mul_left _ h1
      | exact Nat.mul_le_mul_left _ h2
      | exact Nat.mul_le_mul_left _ h3
      | exact Nat.mul_le_mul_left _ h4
      | exact Nat.mul_le_mul_left _ h5

/-- **THE REFINED FLOOR IS NEVER BELOW THE UNCONDITIONAL ONE — with NO side condition.**  At an
    `isZero` node the refined combinator returns the `else` arm and `Cost.min ≤ else`; everywhere
    else the two evaluators agree up to monotone combinators.  Hence, wherever `evalFloorR` is a
    floor at all (i.e. under `zeroTestsFalse`), the interval `[evalFloorR, evalCeil]` is contained
    in the unconditional `[evalFloor, evalCeil]`, and it is a REFINEMENT in the literal sense —
    never a different bracket.  (The `evalFloorR_congr` collapse and `evalB`'s use the same
    `readsVarNP` test, so the two `sum` cases line up branch for branch.) -/
theorem evalFloor_le_evalFloorR :
    ∀ (e : CostExpr) (env : VarEnv) (aenv : ArrEnv),
      Cost.le (e.evalFloor env aenv) (e.evalFloorR env aenv) := by
  intro e
  induction e with
  | lit c => intro _ _; exact Cost.le_refl _
  | rzAt k => intro _ _; exact Cost.le_refl _
  | crzAt k => intro _ _; exact Cost.le_refl _
  | add a b iha ihb =>
      intro env aenv
      simp only [CostExpr.evalFloor, CostExpr.evalB, CostExpr.evalFloorR]
      exact Cost.add_le_add (iha env aenv) (ihb env aenv)
  | iteE p a b iha ihb =>
      intro env aenv
      simp only [CostExpr.evalFloor, CostExpr.evalB, CostExpr.evalFloorR]
      cases p with
      | isZero g =>
          simp only [GPred.floorCombine]
          exact Cost.le_trans (Cost.min_le_right _ _) (ihb env aenv)
      | testBit c n =>
          simp only [GPred.floorCombine]
          exact Cost.min_le_min (iha env aenv) (ihb env aenv)
      | nonzero g =>
          simp only [GPred.floorCombine]
          exact Cost.min_le_min (iha env aenv) (ihb env aenv)
  | sum v lo hi b ih =>
      intro env aenv
      simp only [CostExpr.evalFloor, CostExpr.evalB, CostExpr.evalFloorR]
      by_cases hread : b.readsVarNP v = true
      · simp only [if_pos hread]
        exact foldl_add_le _ _ (fun k => ih _ aenv) _ _ _ (Cost.le_refl _)
      · simp only [if_neg hread]
        exact Cost.scale_le_scale _ (ih _ aenv)
  | sumDown v hi b ih =>
      intro env aenv
      simp only [CostExpr.evalFloor, CostExpr.evalB, CostExpr.evalFloorR]
      by_cases hread : b.readsVarNP v = true
      · simp only [if_pos hread]
        exact foldl_add_le _ _ (fun k => ih _ aenv) _ _ _ (Cost.le_refl _)
      · simp only [if_neg hread]
        exact Cost.scale_le_scale _ (ih _ aenv)

#verify_clean FormalRV.Shor.Program.GateLang.evalFloor_le_evalFloorR

/-- The two-sided bracket `evalFloorR ≤ eval ≤ evalCeil` under the side condition — the sandwich
    the downstream headlines cite.  Its containment in the unconditional bracket
    `[evalFloor, evalCeil]` is `evalFloor_le_evalFloorR` just above (no side condition needed). -/
theorem evalFloorR_sandwich (e : CostExpr) (env : VarEnv) (aenv : ArrEnv)
    (hside : e.zeroTestsFalse env aenv) :
    Cost.le (e.evalFloorR env aenv) (e.eval env aenv) ∧
    Cost.le (e.eval env aenv) (e.evalCeil env aenv) :=
  ⟨evalFloorR_le_eval e env aenv hside, eval_le_evalCeil e env aenv⟩

#verify_clean FormalRV.Shor.Program.GateLang.evalFloorR_sandwich

/-! ### §4b. THE SYNTACTIC HALF — which `isZero` guards an expression is ALLOWED to contain

`evalFloorR_le_eval` above is the SEMANTIC half of the refinement: GIVEN that every `isZero` guard
the evaluation reaches is false, the refined floor is a floor.  Discharging that hypothesis at a
CONCRETE parameter point is a `decide` (§5b).  At SYMBOLIC parameters — the papers' point, where
the folds are thousands wide and nothing reduces — it needs a REFLECTION: a purely syntactic check
that every `isZero` node of the expression is one of the two guard trees the artifact actually
contains, so that §1's two arithmetic lemmas discharge all of them at once.

The check lives here, in the language's namespace, because it mentions no arithmetic; its
soundness proof is §5b″, because that is where §1's lemmas are. -/

/-- **THE FIRST GUARD TREE, VERBATIM FROM THE PARSE** — `((a^(2^(m-1-j)) mod N) · 2^w) mod N`, the
    modular multiplier's "is this window's constant zero?" test, written as a literal `GExpr`.

    It is compared with `==` (`GExpr` derives `DecidableEq`), so the check on the parse is one
    `decide` and no pattern-match subtlety can widen it by accident.  The tree was EXTRACTED from
    `shCEparse`, not copied from the paper: `scratchpad/verify/T10R_binders.lean` collects the
    parse's `isZero` predicates and reports that they are exactly this tree and the next one, in
    that order. -/
def unitWindowGuard : GExpr :=
  .mod (.mul (.mod (.pow (.var "a") (.pow (.lit 2) (.sub (.sub (.var "m") (.lit 1)) (.var "j"))))
                   (.var "N"))
             (.pow (.lit 2) (.var "w")))
       (.var "N")

/-- **THE SECOND GUARD TREE, VERBATIM FROM THE PARSE** —
    `(((N - (ainv^(2^(m-1-j)) mod N)) mod N) · 2^w) mod N`, the uncompute half's additive-inverse
    window constant. -/
def invUnitWindowGuard : GExpr :=
  .mod (.mul (.mod (.sub (.var "N")
                         (.mod (.pow (.var "ainv")
                                     (.pow (.lit 2) (.sub (.sub (.var "m") (.lit 1)) (.var "j"))))
                               (.var "N")))
                   (.var "N"))
             (.pow (.lit 2) (.var "w")))
       (.var "N")

/-- **ONE PREDICATE PASSES THE SHAPE CHECK.**  An `isZero` must be on one of the two guard trees;
    `testBit` and `nonzero` pass unconditionally, because `GPred.floorCombine` takes `Cost.min` at
    those and a minimum needs no side condition. -/
def GPred.isUnitWindowGuard : GPred → Bool
  | .isZero e => e == unitWindowGuard || e == invUnitWindowGuard
  | _         => true

/-- **★ THE SYNTACTIC CHECK.**  Every `isZero` node of the expression is one of the two guard
    trees, AND no `sum`/`sumDown` binder SHADOWS `N`, `a` or `ainv`.

    ⚠ The second conjunct is not decoration: a binder rebinding `N` under a guard would make the
    guard's modulus a fold index rather than the program's parameter, and the coprimality
    hypothesis would then be a fact about a different number.  `shadowingSumProbe_is_refused`
    (§5b″) is the control that this conjunct is live.  The binders `m`, `j` and `w` may be shadowed
    freely — §1's lemmas quantify over their values, so nothing depends on them. -/
def CostExpr.guardsAreUnitWindows : CostExpr → Bool
  | .lit _         => true
  | .rzAt _        => true
  | .crzAt _       => true
  | .add a b       => CostExpr.guardsAreUnitWindows a && CostExpr.guardsAreUnitWindows b
  | .iteE p a b    => GPred.isUnitWindowGuard p && CostExpr.guardsAreUnitWindows a
                        && CostExpr.guardsAreUnitWindows b
  | .sum v _ _ b   => v != "N" && v != "a" && v != "ainv" && CostExpr.guardsAreUnitWindows b
  | .sumDown v _ b => v != "N" && v != "a" && v != "ainv" && CostExpr.guardsAreUnitWindows b

end FormalRV.Shor.Program.GateLang

/-! ## §5. THE CONTROLS — on the PARSE, and on the statement itself -/

namespace FormalRV.Audit.Vanilla.SystemBounds

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusShorRow

set_option maxRecDepth 100000

/-- **THE SUBJECT — the symbolic cost of the PARSED `Shor.prog`.**

    Character for character the expression `SystemBounds/Parse.lean:84` binds as `shCE`; it is
    rebound here under its own name only because `Parse` will import THIS file (design row W2-T11)
    and the reverse import would be a cycle.  The two are definitionally equal, so a downstream
    `rfl` moves any pin between them.

    ⚠ Delete the `prog_env shGadgets` / `prog_def shProgC` binding and this definition — hence
    every control below — stops elaborating.  There is no Lean-side copy of the program. -/
def shCEparse : CostExpr :=
  (Circ.costSym (Circ.pevalAt shGadgets [] [] 24 shProgC)).getD (CostExpr.lit {})

/-- The artifact's own declared witness point (`Shor.qppm`'s `witness` line, and
    `RowClose.lean:875`'s anti-vacuity point): `m = 4, bits = 3, N = 3, a = 2, ainv = 2,
    rec = 19`.  `N = 3` is odd and `> 1`; `a = ainv = 2` is a unit mod 3 — so the hypotheses of
    `modexp_zero_test_false` hold here, which is why the side condition is inhabited below. -/
def floorRWitnessEnv : VarEnv := shorEnv 4 3 3 2 2 19

/-! ### §5a. CTRL-9 — the bracket is NON-DEGENERATE on the parse -/

/-- **CTRL-9.**  The refined floor is strictly below the ceiling at the parse's own witness point:
    `33522 < 36546` on the `t` column.  Had `evalFloorR` collapsed onto `evalCeil` — the way a
    floor built from a `Cost.min` that was secretly `Cost.max`, or an `isZero` resolution that
    picked the wrong arm, would — the two-sided bracket every downstream headline reports would be
    a single point dressed up as an interval, and `#verify_clean` could not see it. -/
theorem floorR_not_eq_ceil_witness :
    (shCEparse.evalFloorR floorRWitnessEnv []).t ≠ (shCEparse.evalCeil floorRWitnessEnv []).t := by
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_not_eq_ceil_witness

/-- The same fact with the ORDER pinned, so "non-degenerate" cannot be read as "in either
    direction": the floor is BELOW the ceiling. -/
theorem floorR_lt_ceil_witness :
    (shCEparse.evalFloorR floorRWitnessEnv []).t < (shCEparse.evalCeil floorRWitnessEnv []).t := by
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_lt_ceil_witness

/-- **THE OTHER DEGENERACY.**  If the `isZero` resolution had done nothing, `evalFloorR` would
    equal `evalFloor` and this file would have bought exactly zero tightening.  `33522 > 762`
    refuses that: the refinement moves the `t` floor by a factor of 44 at the witness. -/
theorem floorR_strictly_above_unconditional_floor_witness :
    (shCEparse.evalFloor floorRWitnessEnv []).t < (shCEparse.evalFloorR floorRWitnessEnv []).t := by
  decide

#verify_clean
  FormalRV.Audit.Vanilla.SystemBounds.floorR_strictly_above_unconditional_floor_witness

/-- The refined floor's `t` column at the witness, pinned.  (Design §B.2 S4's
    `shCE_floorR_witness` — the full five-field vector — belongs to `SystemBounds/Parse.lean`
    (task W2-T11); this is the one projection CTRL-9 needs on its own.) -/
theorem floorR_t_at_witness : (shCEparse.evalFloorR floorRWitnessEnv []).t = 33522 := by
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_t_at_witness

/-! ### §5b. The side condition is INHABITED at the parse's witness

`evalFloorR_le_eval` would be an empty theorem if `zeroTestsFalse` were unsatisfiable on the
artifact's cost expression.  It is not: the checker says so, by `decide`, at the artifact's own
declared witness point. -/

/-- The Boolean checker accepts `Shor.prog`'s cost expression at the witness point: every
    `isZero` guard the evaluation reaches is false there. -/
theorem shCEparse_zeroTestsFalseB_witness :
    shCEparse.zeroTestsFalseB floorRWitnessEnv [] = true := by decide

/-- …hence the `Prop` side condition holds, and… -/
theorem shCEparse_zeroTestsFalse_witness : shCEparse.zeroTestsFalse floorRWitnessEnv [] :=
  zeroTestsFalse_of_B shCEparse floorRWitnessEnv [] shCEparse_zeroTestsFalseB_witness

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEparse_zeroTestsFalseB_witness
#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEparse_zeroTestsFalse_witness

/-- …the headline applies to the PARSE at that point.  This is `evalFloorR_le_eval` used, not
    restated: the `Cost.le` below is produced by the general theorem, not by `decide`. -/
theorem floorR_le_eval_at_witness :
    Cost.le (shCEparse.evalFloorR floorRWitnessEnv []) (shCEparse.eval floorRWitnessEnv []) :=
  evalFloorR_le_eval shCEparse floorRWitnessEnv [] shCEparse_zeroTestsFalse_witness

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_le_eval_at_witness

/-- The two-sided bracket on the parse, both sides from the general theorems. -/
theorem floorR_sandwich_at_witness :
    Cost.le (shCEparse.evalFloorR floorRWitnessEnv []) (shCEparse.eval floorRWitnessEnv []) ∧
    Cost.le (shCEparse.eval floorRWitnessEnv []) (shCEparse.evalCeil floorRWitnessEnv []) :=
  evalFloorR_sandwich shCEparse floorRWitnessEnv [] shCEparse_zeroTestsFalse_witness

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_sandwich_at_witness

/-! ### §5b′. THE SAME AT A SECOND PARAMETER POINT — a one-point control is a coincidence

`m = 3, bits = 3, N = 15, a = 2, ainv = 8` (design §G.4): a different modulus, a different pair of
units, a different `m`, hence a different fold length in every `sum`.  Both the side condition and
the strict bracket survive it, so neither is an artefact of the witness's particular numbers.

⚠ This point is NOT `legalAt` (`bits = 3` is too narrow for `N = 15`: `2·15 = 30 > 2^3 = 8`); it
is a control on the EVALUATOR under the odd/coprime hypotheses only, not a second Shor instance.
A legal second point would be e.g. `⟨4, 5, 15, 2, 8, 27⟩`. -/

/-- The side condition is inhabited at the second point too — every `isZero` guard the evaluation
    reaches is false at `N = 15, a = 2, ainv = 8` as well. -/
def floorRSecondEnv : VarEnv := shorEnv 3 3 15 2 8 100

theorem shCEparse_zeroTestsFalseB_second_point :
    shCEparse.zeroTestsFalseB floorRSecondEnv [] = true := by decide

theorem shCEparse_zeroTestsFalse_second_point : shCEparse.zeroTestsFalse floorRSecondEnv [] :=
  zeroTestsFalse_of_B shCEparse floorRSecondEnv [] shCEparse_zeroTestsFalseB_second_point

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEparse_zeroTestsFalseB_second_point
#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEparse_zeroTestsFalse_second_point

/-- CTRL-9 AGAIN, at the second point: the refined floor's `t` (25141, `#eval`'d below) is
    strictly under the ceiling's, so the bracket is non-degenerate here too. -/
theorem floorR_lt_ceil_second_point :
    (shCEparse.evalFloorR floorRSecondEnv []).t < (shCEparse.evalCeil floorRSecondEnv []).t := by
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_lt_ceil_second_point

/-- …and the headline applies there, from the general theorem. -/
theorem floorR_sandwich_at_second_point :
    Cost.le (shCEparse.evalFloorR floorRSecondEnv []) (shCEparse.eval floorRSecondEnv []) ∧
    Cost.le (shCEparse.eval floorRSecondEnv []) (shCEparse.evalCeil floorRSecondEnv []) :=
  evalFloorR_sandwich shCEparse floorRSecondEnv [] shCEparse_zeroTestsFalse_second_point

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_sandwich_at_second_point

/-! ### §5b″. ★★ THE SIDE CONDITION AT SYMBOLIC PARAMETERS — the reflection

§5b and §5b′ inhabit `zeroTestsFalse` by `decide`, at two SMALL concrete points.  That is enough to
show the headline is not vacuous and not enough for anything else: at the papers' point nothing
reduces (the folds are thousands wide, and `eval` would have to compute `a^(2^4095) mod N`), so a
`decide` cannot reach it and design §B.3 R3 — the refined floor as a LOWER BOUND at RSA — would
stay out of reach.

This section closes that gap.  It is a two-step composition, and neither step is new mathematics:

  1. `shCEparse_guardsAreUnitWindows` — a SYNTACTIC `decide` (the expression is CLOSED; it does not
     mention the parameters at all) saying every `isZero` node of the parse is one of §4b's two
     guard trees and no binder shadows `N`/`a`/`ainv`.
  2. `zeroTestsFalse_of_unitWindowGuards` — an induction over `CostExpr` turning that syntactic
     fact plus §1's `modexp_zero_test_false` / `modinv_zero_test_false` into the side condition, at
     ANY environment binding `N`, `a`, `ainv` to an odd modulus `> 1` and two of its units.

The composition is `shCEparse_zeroTestsFalse_symbolic`, and `shCEparse_floorR_le_eval` is then the
headline applied to the parse under the design's named arithmetic hypotheses — `N` odd (NOT in the
parsed `requires`; see the header and `floorR_needs_N_odd`), `N > 1`, and the coprimality pair
(which IS in it, via `coprime_of_mul_mod_eq_one`). -/

/-- `GExpr.eval` on a variable IS the named lookup — spelled once so the guard-tree cases below can
    be stated in terms of `envLook` and rewritten with the environment hypotheses. -/
private theorem evalVarLook (env : VarEnv) (aenv : ArrEnv) (s : String) :
    GExpr.eval env aenv (.var s) = (envLook env s).getD 0 := rfl

/-- **★★ THE REFLECTION.**  If every `isZero` node of `e` is one of the artifact's two guard trees
    (and no binder shadows the three parameters those trees name), then at ANY environment binding
    `N` to an odd modulus `> 1` and `a`, `ainv` to units mod `N`, EVERY `isZero` guard the
    evaluation reaches is false — which is exactly `evalFloorR_le_eval`'s side condition.

    The `sum`/`sumDown` cases are where the shadowing conjunct of `guardsAreUnitWindows` is spent:
    the induction hypothesis is applied at `(v, k) :: env`, and the three lookups survive that
    extension only because `v` is none of `"N"`, `"a"`, `"ainv"` (`envLook_cons_ne`).  The `isZero`
    case is where §1 is spent: the guard tree's value under `envLook` is literally the ℕ expression
    `modexp_zero_test_false` / `modinv_zero_test_false` refutes, with the binder values `m`, `j`,
    `w` entering only as the exponent and the window shift, over which both lemmas quantify. -/
theorem zeroTestsFalse_of_unitWindowGuards {N a ainv : Nat}
    (hN : 1 < N) (hodd : N % 2 = 1) (hcopA : Nat.Coprime a N) (hcopAinv : Nat.Coprime ainv N) :
    ∀ (e : CostExpr) (env : VarEnv) (aenv : ArrEnv),
      CostExpr.guardsAreUnitWindows e = true →
      envLook env "N" = some N → envLook env "a" = some a → envLook env "ainv" = some ainv →
      e.zeroTestsFalse env aenv := by
  intro e
  induction e with
  | lit c => intro _ _ _ _ _ _; trivial
  | rzAt k => intro _ _ _ _ _ _; trivial
  | crzAt k => intro _ _ _ _ _ _; trivial
  | add x y ihx ihy =>
      intro env aenv hshape hlookN hlookA hlookAinv
      simp only [CostExpr.guardsAreUnitWindows, Bool.and_eq_true] at hshape
      exact ⟨ihx env aenv hshape.1 hlookN hlookA hlookAinv,
             ihy env aenv hshape.2 hlookN hlookA hlookAinv⟩
  | iteE p x y ihx ihy =>
      intro env aenv hshape hlookN hlookA hlookAinv
      simp only [CostExpr.guardsAreUnitWindows, Bool.and_eq_true] at hshape
      obtain ⟨⟨hpred, hx⟩, hy⟩ := hshape
      refine ⟨?_, ihx env aenv hx hlookN hlookA hlookAinv,
                  ihy env aenv hy hlookN hlookA hlookAinv⟩
      cases p with
      | testBit c n => trivial
      | nonzero g => trivial
      | isZero g =>
          simp only [GPred.isUnitWindowGuard, Bool.or_eq_true, beq_iff_eq] at hpred
          show GExpr.eval env aenv g ≠ 0
          rcases hpred with hguard | hguard
          · subst hguard
            show ((((envLook env "a").getD 0) ^
                    (2 ^ (((envLook env "m").getD 0 - 1) - ((envLook env "j").getD 0)))
                    % ((envLook env "N").getD 0))
                  * 2 ^ ((envLook env "w").getD 0)) % ((envLook env "N").getD 0) ≠ 0
            rw [hlookN, hlookA]
            exact modexp_zero_test_false hN hodd hcopA
          · subst hguard
            show (((((envLook env "N").getD 0) -
                    (((envLook env "ainv").getD 0) ^
                      (2 ^ (((envLook env "m").getD 0 - 1) - ((envLook env "j").getD 0)))
                      % ((envLook env "N").getD 0)))
                    % ((envLook env "N").getD 0))
                  * 2 ^ ((envLook env "w").getD 0)) % ((envLook env "N").getD 0) ≠ 0
            rw [hlookN, hlookAinv]
            exact modinv_zero_test_false hN hodd hcopAinv
  | sum v lo hi b ih =>
      intro env aenv hshape hlookN hlookA hlookAinv
      simp only [CostExpr.guardsAreUnitWindows, Bool.and_eq_true, bne_iff_ne, ne_eq] at hshape
      obtain ⟨⟨⟨hvN, hvA⟩, hvAinv⟩, hb⟩ := hshape
      intro k _
      exact ih _ aenv hb (by rw [envLook_cons_ne _ _ hvN, hlookN])
        (by rw [envLook_cons_ne _ _ hvA, hlookA])
        (by rw [envLook_cons_ne _ _ hvAinv, hlookAinv])
  | sumDown v hi b ih =>
      intro env aenv hshape hlookN hlookA hlookAinv
      simp only [CostExpr.guardsAreUnitWindows, Bool.and_eq_true, bne_iff_ne, ne_eq] at hshape
      obtain ⟨⟨⟨hvN, hvA⟩, hvAinv⟩, hb⟩ := hshape
      intro k _
      exact ih _ aenv hb (by rw [envLook_cons_ne _ _ hvN, hlookN])
        (by rw [envLook_cons_ne _ _ hvA, hlookA])
        (by rw [envLook_cons_ne _ _ hvAinv, hlookAinv])

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.zeroTestsFalse_of_unitWindowGuards

/-- **THE PARSE PASSES THE SYNTACTIC CHECK.**  Note what this `decide` does NOT depend on: no
    parameter point, no environment, no arithmetic.  `shCEparse` is a CLOSED term, so this is a
    finite traversal of the cost expression the parser produced — 2 `isZero` nodes, both matched
    against §4b's literal trees, and every `sum`/`sumDown` binder (`i`, `j`, `r`, `w`, `b`, `k`,
    `s`) checked against `"N"`, `"a"`, `"ainv"`. -/
theorem shCEparse_guardsAreUnitWindows :
    CostExpr.guardsAreUnitWindows shCEparse = true := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEparse_guardsAreUnitWindows

/-- **★★ THE SIDE CONDITION ON THE PARSE, AT SYMBOLIC PARAMETERS.**  This is the theorem the
    OPEN note in the previous revision of this file recorded as missing.  It says: at EVERY
    `shorEnv m bits N a ainv rec` with `N` odd and `> 1` and `a`, `ainv` units mod `N` — the
    design's named hypotheses, of which `N` odd is NOT a parsed-`requires` fact — every `isZero`
    guard `Shor.prog`'s cost expression reaches is false.  No parameter is concrete; nothing is
    evaluated. -/
theorem shCEparse_zeroTestsFalse_symbolic (m bits N a ainv rec : Nat)
    (hN : 1 < N) (hodd : N % 2 = 1) (hcopA : Nat.Coprime a N) (hcopAinv : Nat.Coprime ainv N) :
    shCEparse.zeroTestsFalse (shorEnv m bits N a ainv rec) [] :=
  zeroTestsFalse_of_unitWindowGuards hN hodd hcopA hcopAinv shCEparse
    (shorEnv m bits N a ainv rec) [] shCEparse_guardsAreUnitWindows rfl rfl rfl

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEparse_zeroTestsFalse_symbolic

/-- **★★★ THE REFINED FLOOR IS A LOWER BOUND ON THE PARSE, AT EVERY PARAMETER POINT WITH `N`
    ODD, `N > 1` AND `a`, `ainv` UNITS MOD `N`.**  Design §B.3 R3.  The `Cost.le` is produced by
    the general theorem `evalFloorR_le_eval` applied to `Shor.prog`'s own cost expression, and
    nothing here is concrete.

    ⚠ THE HYPOTHESES ARE THE DESIGN'S, NOT THE PARSED `requires`'.  `hodd` is NOT implied by
    `ShorPt.legalAt` (which admits `N = 4`), and it is necessary: `floorR_needs_N_odd` (§5c)
    refutes this statement's conclusion at a `legalAt`-admitted even point.  `hcopA`/`hcopAinv`
    ARE implied by the parsed conjunct `(a·ainv) % N = 1` (`coprime_of_mul_mod_eq_one`).  Do not
    weaken this to `∀ p, p.legalAt dim → …`; carry `hodd` explicitly.

    ⚠ WHAT THIS DOES AND DOES NOT SAY.  It says the refined floor never exceeds the exact cost —
    at RSA parameters as much as at the witness.  It does NOT say what either number IS at RSA:
    this file evaluates nothing there, and the exact cost is not even computable there.  A
    downstream module reporting an RSA interval must evaluate the two endpoints itself and label
    those evaluations as computed. -/
theorem shCEparse_floorR_le_eval (m bits N a ainv rec : Nat)
    (hN : 1 < N) (hodd : N % 2 = 1) (hcopA : Nat.Coprime a N) (hcopAinv : Nat.Coprime ainv N) :
    Cost.le (shCEparse.evalFloorR (shorEnv m bits N a ainv rec) [])
            (shCEparse.eval (shorEnv m bits N a ainv rec) []) :=
  evalFloorR_le_eval shCEparse (shorEnv m bits N a ainv rec) []
    (shCEparse_zeroTestsFalse_symbolic m bits N a ainv rec hN hodd hcopA hcopAinv)

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEparse_floorR_le_eval

/-- The two-sided bracket on the parse at symbolic parameters — the form design §B.3 R3 cites. -/
theorem shCEparse_floorR_sandwich_symbolic (m bits N a ainv rec : Nat)
    (hN : 1 < N) (hodd : N % 2 = 1) (hcopA : Nat.Coprime a N) (hcopAinv : Nat.Coprime ainv N) :
    Cost.le (shCEparse.evalFloorR (shorEnv m bits N a ainv rec) [])
            (shCEparse.eval (shorEnv m bits N a ainv rec) []) ∧
    Cost.le (shCEparse.eval (shorEnv m bits N a ainv rec) [])
            (shCEparse.evalCeil (shorEnv m bits N a ainv rec) []) :=
  evalFloorR_sandwich shCEparse (shorEnv m bits N a ainv rec) []
    (shCEparse_zeroTestsFalse_symbolic m bits N a ainv rec hN hodd hcopA hcopAinv)

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEparse_floorR_sandwich_symbolic

/-! ### §5b‴. THE SYMBOLIC HEADLINE REACHES RSA-SIZED PARAMETERS

A ∀-theorem is worth what its hypotheses are worth.  §G.2's parameter point is
`N = 2^2047 + 1`, `a = 2`, `ainv = 2^2046 + 1` — and `2 · ainv = N + 1`, so `ainv` really is `a`'s
inverse mod `N`.  The three lemmas below discharge the arithmetic precondition for that WHOLE
FAMILY (`N = 2^(k+1)+1`, `a = 2`, `ainv = 2^k+1`, every `k`), so `shCEparse_floorR_le_eval` is a
theorem at RSA size and not merely a theorem that could be one.  `k = 2046` is the design's point;
`k = 0` is the artifact's own witness modulus `N = 3`, which is the link back to §5b's pinned
numbers. -/

/-- **A NUMBER WHOSE DOUBLE IS `N + 1` IS A UNIT MOD `N`** — `gcd(y, N)` divides `2y = N + 1` and
    divides `N`, hence divides `1`.  This is the RSA point's `ainv` hypothesis in one line, and it
    is the general fact, not a computation at any particular size. -/
theorem coprime_of_two_mul_eq_succ {y N : Nat} (hdouble : 2 * y = N + 1) : Nat.Coprime y N := by
  unfold Nat.Coprime
  have hdvdY : Nat.gcd y N ∣ y := Nat.gcd_dvd_left _ _
  have hdvdN : Nat.gcd y N ∣ N := Nat.gcd_dvd_right _ _
  have hdvdDouble : Nat.gcd y N ∣ 2 * y := Dvd.dvd.mul_left hdvdY 2
  rw [hdouble] at hdvdDouble
  have hdvdOne : Nat.gcd y N ∣ (N + 1) - N := Nat.dvd_sub hdvdDouble hdvdN
  simpa using hdvdOne

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.coprime_of_two_mul_eq_succ

/-- `2^(k+1) + 1` is odd — the parity half of the RSA point's precondition, at every `k`. -/
theorem two_pow_succ_add_one_odd (k : Nat) : (2 ^ (k + 1) + 1) % 2 = 1 := by
  obtain ⟨c, hc⟩ : (2 : Nat) ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
  omega

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.two_pow_succ_add_one_odd

/-- **★★★ THE LOWER BOUND HOLDS AT THE PAPERS'-SIZED PARAMETER FAMILY.**  For every `k` (the
    design's RSA point is `k = 2046`, `m = 4096`, `bits = 2049`), the refined floor of the PARSED
    `Shor.prog` is below its exact cost at `N = 2^(k+1)+1`, `a = 2`, `ainv = 2^k+1`.  Every
    hypothesis of `shCEparse_floorR_le_eval` is discharged here — `N > 1` and `N` odd from the
    power of two, `a = 2` a unit because `N` is odd, `ainv` a unit because `2·ainv = N+1`.

    Nothing is evaluated: the statement is an ORDERING between two expressions, one of which
    (`eval`) is not computable at `k = 2046` at all. -/
theorem floorR_le_eval_at_rsa_shaped_points (k m bits rec : Nat) :
    Cost.le (shCEparse.evalFloorR (shorEnv m bits (2 ^ (k + 1) + 1) 2 (2 ^ k + 1) rec) [])
            (shCEparse.eval (shorEnv m bits (2 ^ (k + 1) + 1) 2 (2 ^ k + 1) rec) []) := by
  have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
  have hodd : (2 ^ (k + 1) + 1) % 2 = 1 := two_pow_succ_add_one_odd k
  refine shCEparse_floorR_le_eval m bits _ 2 _ rec (by omega) hodd
    (two_coprime_of_odd _ hodd) (coprime_of_two_mul_eq_succ ?_)
  have hsplit : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  omega

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_le_eval_at_rsa_shaped_points

/-! ### §5b⁗. CONTROLS ON THE REFLECTION ITSELF

The reflection could be green and empty in three ways: the syntactic check could accept
everything, the symbolic route could prove something weaker than the `decide` route already had,
or the shadowing conjunct could be dead.  One control each.

The first of the three — `zeroGuardProbe_is_refused_by_the_shape_check` — is stated in §5c
below rather than here, beside the `zeroGuardProbe` definition it names: Lean needs that
definition in scope before the theorem, and stating it above turns the name into an
auto-bound free variable that `decide` cannot see. -/

/-- **THE SYMBOLIC ROUTE REACHES THE PINNED POINT.**  `k = 0, m = 4, bits = 3, rec = 19` IS the
    artifact's witness environment (`N = 3, a = 2, ainv = 2`), where §5a pins the floor at 33522
    and the value at 35370 by `decide`.  So the ∀-theorem's hypotheses are satisfiable, and the
    conclusion it delivers there is the same `Cost.le` the concrete route delivered — the
    reflection did not quietly prove a different, weaker statement. -/
theorem floorR_le_eval_at_witness_via_symbolic :
    Cost.le (shCEparse.evalFloorR floorRWitnessEnv []) (shCEparse.eval floorRWitnessEnv []) :=
  floorR_le_eval_at_rsa_shaped_points 0 4 3 19

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_le_eval_at_witness_via_symbolic

/-- **THE SHADOWING CONJUNCT IS LIVE.**  This probe's `isZero` IS the first guard tree — the shape
    half of the check passes — but a `sum` binder named `"N"` rebinds the modulus underneath it, so
    the guard would be tested at a fold index rather than at the program's `N` and §1's arithmetic
    would say nothing about it.  `guardsAreUnitWindows` refuses it.  Delete the `v != "N"`
    conjunct from §4b and this theorem fails; `zeroTestsFalse_of_unitWindowGuards` would then be
    unprovable, which is the honest signal. -/
def shadowingSumProbe : CostExpr :=
  .sum "N" (.lit 0) (.lit 1) (.iteE (.isZero unitWindowGuard) (.lit {}) (.lit {}))

theorem shadowingSumProbe_is_refused :
    CostExpr.guardsAreUnitWindows shadowingSumProbe = false := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shadowingSumProbe_is_refused

/-- …and the shape half alone WOULD have passed it, which is what makes the previous theorem a
    control on the shadowing conjunct specifically rather than on the shape check again. -/
theorem shadowingSumProbe_passes_the_shape_half :
    GPred.isUnitWindowGuard (.isZero unitWindowGuard) = true := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shadowingSumProbe_passes_the_shape_half

/-! ### §5c. NEGATIVE CONTROLS — the hypotheses are doing work -/

/-- **THE SIDE CONDITION IS NECESSARY.**  Design §A.5 states `evalFloorR_le_eval` with only
    `ShorPt` hypotheses and no side condition.  This two-node expression refutes that statement:
    its `isZero` predicate is TRUE (`0 = 0`), `eval` takes the empty `then` arm, `evalFloorR`
    takes the `{t := 5}` `else` arm, and `5 ≤ 0` is false — at every parameter point, however odd
    and coprime.  So the `zeroTestsFalse` hypothesis of the headline is not decoration. -/
def zeroGuardProbe : CostExpr :=
  .iteE (.isZero (.lit 0)) (.lit {}) (.lit { t := 5 })

theorem evalFloorR_needs_the_side_condition :
    ¬ Cost.le (zeroGuardProbe.evalFloorR [] []) (zeroGuardProbe.eval [] []) := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.evalFloorR_needs_the_side_condition

/-- …and the side condition is exactly what that probe fails. -/
theorem zeroGuardProbe_fails_the_side_condition :
    zeroGuardProbe.zeroTestsFalseB [] [] = false := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.zeroGuardProbe_fails_the_side_condition

/-- **THE SYNTACTIC CHECK REFUSES A FOREIGN GUARD.**  `zeroGuardProbe`'s `isZero` is on `lit 0`,
    not on either guard tree, so `guardsAreUnitWindows` rejects it — as it must, since the two
    theorems just above prove the refined floor is NOT a floor for that expression.  A check that
    accepted everything would make `zeroTestsFalse_of_unitWindowGuards` a proof of a false
    statement.  (This is the first of §5b⁗'s three controls on the reflection, stated down here
    because the probe it names is defined in this section.) -/
theorem zeroGuardProbe_is_refused_by_the_shape_check :
    CostExpr.guardsAreUnitWindows zeroGuardProbe = false := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.zeroGuardProbe_is_refused_by_the_shape_check

/-- **THE COPRIMALITY PAIR FROM THE PARSED CONJUNCT.**  The parsed `requires` (`shCons_decode`)
    carries `(a·ainv) % N = 1`; this turns that ONE conjunct into the two `Nat.Coprime` hypotheses
    of `shCEparse_floorR_le_eval`, so a consumer discharges them from the parse rather than
    restating coprimality in ℕ.  `gcd(a, N)` divides `a·ainv` and `N·⌊a·ainv/N⌋`, hence their
    difference, which is the residue `1`. -/
theorem coprime_of_mul_mod_eq_one {a ainv N : Nat} (hunit : (a * ainv) % N = 1) :
    Nat.Coprime a N ∧ Nat.Coprime ainv N := by
  have key : ∀ x y : Nat, (x * y) % N = 1 → Nat.Coprime x N := by
    intro x y hxy
    unfold Nat.Coprime
    have hdvdProd : Nat.gcd x N ∣ x * y := Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) y
    have hdvdQuot : Nat.gcd x N ∣ N * (x * y / N) :=
      Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) _
    have hsplit : x * y = N * (x * y / N) + (x * y) % N := (Nat.div_add_mod (x * y) N).symm
    rw [hxy] at hsplit
    have hdvdOne : Nat.gcd x N ∣ x * y - N * (x * y / N) := Nat.dvd_sub hdvdProd hdvdQuot
    have hone : x * y - N * (x * y / N) = 1 := by omega
    rw [hone] at hdvdOne
    exact Nat.eq_one_of_dvd_one hdvdOne
  exact ⟨key a ainv hunit, key ainv a (by rw [Nat.mul_comm]; exact hunit)⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.coprime_of_mul_mod_eq_one

/-- **A POINT THE PARSED `requires` ADMITS AND `N` ODD REFUSES.**  `m = 4, bits = 3, N = 4,
    a = ainv = 3, rec = 19`.  Every conjunct of `Parse.lean`'s `ShorPt.legalAt 27` — the
    consequent of `shCons_decode` — holds here: `0 < 4`, `1 ≤ 3`, `2·4 ≤ 2^3`, `3·3 % 4 = 1`,
    `4 + 4·3 + 3 ≤ 19`, `19 + 4 + 4 ≤ 27`, `3 % 4 ≠ 1`.  `N = 4` is even. -/
def evenLegalEnv : VarEnv := shorEnv 4 3 4 3 3 19

/-- ⚠ RESTATED IN ℕ, NOT THE PARSE.  This file cannot import `Parse.lean` (row W2-T11 makes
    `Parse` import THIS file), so the tie between these seven conjuncts and the parsed `requires`
    is `Parse.lean`'s `legalAt_of_holds`, not anything here.  The conjuncts are copied from
    `ShorPt.legalAt` verbatim, in its order, with `dim = 27` (the witness's own `dim`). -/
theorem evenLegalEnv_meets_the_parsed_requires_arithmetic :
    0 < 4 ∧ 1 ≤ 3 ∧ 2 * 4 ≤ 2 ^ 3 ∧ (3 * 3) % 4 = 1 ∧ 4 + 4 * 3 + 3 ≤ 19 ∧ 19 + 4 + 4 ≤ 27
      ∧ 3 % 4 ≠ 1 := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.evenLegalEnv_meets_the_parsed_requires_arithmetic

/-- **★ `N` ODD IS NECESSARY, ON THE PARSE.**  At `evenLegalEnv` the refined floor is NOT below
    the exact cost: refined `t = 33522` against exact `t = 23610` (`#eval`'d below).  The reason is
    the modulus: `3·2^w ≡ 0 (mod 4)` for `w ≥ 2`, so the first `isZero` guard is TRUE at some
    windows, `eval` takes its cheap `then` arm, and the resolved `else` arm overshoots.

    Consequences for every consumer of this file: (1) `∀ p, p.legalAt dim → Cost.le (floorR) (eval)`
    is FALSE, since this point is `legalAt 27`; (2) `hodd` in `shCEparse_floorR_le_eval` cannot be
    dropped or derived from the parsed `requires`; (3) an RSA-point bracket must be reported as
    holding under `N` odd (there: `two_pow_succ_add_one_odd 2046`), never "under the artifact's own
    `requires`". -/
theorem floorR_needs_N_odd :
    ¬ Cost.le (shCEparse.evalFloorR evenLegalEnv []) (shCEparse.eval evenLegalEnv []) := by
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_needs_N_odd

/-- **THE ARITHMETIC LEMMA IS NOT VACUOUS** — its hypotheses are inhabited at the artifact's own
    witness parameters (`N = 3`, `a = 2`), and the conclusion is a real non-zero residue there. -/
theorem modexp_zero_test_false_is_not_vacuous :
    (3 : Nat) % 2 = 1 ∧ (1 : Nat) < 3 ∧ Nat.Coprime 2 3 ∧
      ((2 ^ (2 ^ 1) % 3) * 2 ^ 2) % 3 ≠ 0 := by
  refine ⟨rfl, by omega, by decide, ?_⟩
  exact modexp_zero_test_false (by omega) rfl (by decide)

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.modexp_zero_test_false_is_not_vacuous

/-- **`N > 1` IS NECESSARY** in `modexp_zero_test_false`: at `N = 1` — which is odd, and to which
    every `x` is coprime — the residue IS zero, so dropping the hypothesis would make the lemma
    false rather than merely weaker. -/
theorem modexp_zero_test_needs_N_gt_one :
    (1 : Nat) % 2 = 1 ∧ Nat.Coprime 2 1 ∧ ((2 ^ (2 ^ 1) % 1) * 2 ^ 2) % 1 = 0 := by
  refine ⟨rfl, by decide, by decide⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.modexp_zero_test_needs_N_gt_one

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.modexp_zero_test_false
#verify_clean FormalRV.Audit.Vanilla.SystemBounds.modinv_zero_test_false

/-! ### COMPUTED, NOT VERIFIED

`#eval`/`#guard` — "compiles and counts", not kernel-checked theorems.  The numbers are the ones
`scratchpad/design/probes/reuse-first_refined_floor.out:1` and `reuse-first_evalceil_papers.out`
measured; every one of them that a headline depends on has a `decide`-proved twin above. -/

#eval shCEparse.evalFloorR floorRWitnessEnv []
#eval shCEparse.eval floorRWitnessEnv []
#eval shCEparse.evalCeil floorRWitnessEnv []
#eval shCEparse.evalFloor floorRWitnessEnv []

#guard shCEparse.evalFloorR floorRWitnessEnv [] ==
  { t := 33522, toff := 4788, cliff := 10398, rot := 20742, meas := 4 }
#guard shCEparse.eval floorRWitnessEnv [] ==
  { t := 35370, toff := 5052, cliff := 10494, rot := 20742, meas := 4 }
#guard shCEparse.evalCeil floorRWitnessEnv [] ==
  { t := 36546, toff := 5220, cliff := 10542, rot := 20742, meas := 4 }
#guard shCEparse.evalFloor floorRWitnessEnv [] ==
  { t := 762, toff := 108, cliff := 30, rot := 6, meas := 4 }

-- The second parameter point (design §G.4) — a one-point design is a one-point coincidence.
#eval shCEparse.evalFloorR (shorEnv 3 3 15 2 8 100) []
#eval shCEparse.eval (shorEnv 3 3 15 2 8 100) []
#eval shCEparse.evalCeil (shorEnv 3 3 15 2 8 100) []
#eval shCEparse.evalFloor (shorEnv 3 3 15 2 8 100) []
#guard shCEparse.evalFloorR (shorEnv 3 3 15 2 8 100) [] ==
  { t := 25141, toff := 3591, cliff := 7794, rot := 15554, meas := 3 }

-- The `legalAt`-admitted EVEN point (`floorR_needs_N_odd`): refined floor ABOVE the exact cost,
-- and the side condition's checker says why (`false`: a reached `isZero` guard is true there).
#eval shCEparse.evalFloorR evenLegalEnv []
#eval shCEparse.eval evenLegalEnv []
#eval shCEparse.zeroTestsFalseB evenLegalEnv []
#guard (shCEparse.evalFloorR evenLegalEnv []).t == 33522
#guard (shCEparse.eval evenLegalEnv []).t == 23610
#guard shCEparse.zeroTestsFalseB evenLegalEnv [] == false

end FormalRV.Audit.Vanilla.SystemBounds
