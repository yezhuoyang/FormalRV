import FormalRV.Audit.Textbook.Resource.Logical.SystemBounds.Parse
import FormalRV.Audit.Textbook.Resource.Logical.SystemBounds.FloorR
import FormalRV.Audit.Textbook.Resource.Logical.SystemBounds.IqftLadder

/-!
# The RSA-2048 point of `Shor.prog`: cost ceiling and refined floor

This module is the papers'-point column of the vanilla-Shor system-bounds lane. It pins, at the RSA-2048
parameter point `rsaPoint`, the ceiling and the refined floor of the cost expression that `Circ.costSym`
extracts from the parsed `Shor.prog` (not from a Lean twin of it): `shCE_ceil_rsa`, `shCE_floorR_rsa` and
their control-free forms `shCEfree_ceil_rsa`, `shCEfree_floorR_rsa`, with the two-sided sandwich
`shCE_sandwich_rsa`. The numbers here are recomputed by this module's own `decide`s from the closed form,
at the legal point `bits = 2049`.

## What it reads

`shCE` / `shCEfree` (`Parse`): `Circ.costSym (Circ.pevalAt shGadgets [] [] 24 shProgC)`, the control-full
and control-eliminated cost expressions of the parse; `CostExpr.evalCeil`, `CostExpr.evalFloor` and
`eval_le_evalCeil` (`CostBounds`); `CostExpr.evalFloorR` and `floorR_le_eval_at_rsa_shaped_points`
(`FloorR`); `iqft_ladder`, `iqftFold`, `iqftForm`, `iqftLadderCell` (`IqftLadder`).

## Why there is a splice (§2–§4)

`evalCeil` collapses every loop whose body does not read its own binder to a `Cost.scale`. Exactly one
node of `shCE` escapes that collapse: the inverse-QFT ladder `Σ i<m ( Σ s<i crz(i−s) + H )`, whose inner
bound is the outer index; at `m = 4096` that node alone is 8.4 × 10⁶ kernel fold steps. §2 replaces that
one node by an index-free expression of equal value (`iqft_ladder`), after which the RSA pin is a handful
of multiplications. The replacement is a theorem about `evalB`/`evalFloorR` (`evalB_substND`,
`evalFloorR_substND`), not a redefinition: `shCE` itself is never touched, and `ladder_node_occurs_once`
shows the splice fires.

## What is and is not a bound

`shCE_ceil_rsa` / `shCE_floorR_rsa` are equations about the two evaluators. The ceiling is an upper bound
on the parse's exact cost at every point (`eval_le_evalCeil`, unconditional). The refined floor is a
lower bound only under `FloorR`'s side condition, discharged here by
`floorR_le_eval_at_rsa_shaped_points` at `k = 2046`, which needs `N` odd, a fact that is not a conjunct of
the parsed `requires`. §5 states the sandwich with that dependency written into it.

## Anti-vacuity controls

- `rsaPoint_legal`, with the inhabitant `(N, a, ainv) = (2^2047+1, 2, 2^2046+1)`: `2·ainv = N + 1`, so
  `a·ainv ≡ 1`, and `N` is odd and `> 1`.
- `vanilla_toff_vs_ge2021` pins the Toffoli ratio against GE2021's reported `2.7 × 10⁹` to `[891, 892)`.
- `ceil_floor_gap_rsa`: the refined floor is within 10 % of the ceiling on the `t` column, and
  `ten_percent_gate_refuted_on_the_control_free_pair` shows the same gate is false for the
  control-eliminated pair (13.0 % there).
- `ladder_node_occurs_once` / `splice_changes_the_expression`: the splice is not the identity.
- `shCE_ceil_independent_of_N_a_ainv_rsa`: the ceiling does not read `N`, `a`, `ainv`.
- `floorR_lt_ceil_rsa`: the bracket at RSA is non-degenerate.

The `#eval`/`#guard` results under the "computed, not verified" header of §7 are not theorems.
-/

namespace FormalRV.Audit.Vanilla.SystemBounds

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.CorpusShorRow

set_option maxRecDepth 100000

/-! ## §0.  Local arithmetic plumbing

Field projections of `Cost.add` / `Cost.scale` as `rfl` lemmas, and two fold lemmas.  Both fold
lemmas exist in `IqftLadder.lean` but are `private` there, so they are re-proved (not re-derived
differently) here; the proofs are the same three lines.  `Cost.add` and `crzCost` are never in
one `simp` set — a measured non-terminating loop (`FormalRV/Audit/Textbook/Resource/Logical/SystemBounds/IqftLadder.lean`). -/

private theorem costEqF {a b : Cost} (ht : a.t = b.t) (hto : a.toff = b.toff)
    (hc : a.cliff = b.cliff) (hr : a.rot = b.rot) (hm : a.meas = b.meas) : a = b := by
  cases a; cases b; simp_all

private theorem addT (a b : Cost) : (a + b).t = a.t + b.t := rfl
private theorem addToff (a b : Cost) : (a + b).toff = a.toff + b.toff := rfl
private theorem addCliff (a b : Cost) : (a + b).cliff = a.cliff + b.cliff := rfl
private theorem addRot (a b : Cost) : (a + b).rot = a.rot + b.rot := rfl
private theorem addMeas (a b : Cost) : (a + b).meas = a.meas + b.meas := rfl

private theorem scaleT (n : Nat) (c : Cost) : (Cost.scale n c).t = n * c.t := rfl
private theorem scaleToff (n : Nat) (c : Cost) : (Cost.scale n c).toff = n * c.toff := rfl
private theorem scaleCliff (n : Nat) (c : Cost) : (Cost.scale n c).cliff = n * c.cliff := rfl
private theorem scaleRot (n : Nat) (c : Cost) : (Cost.scale n c).rot = n * c.rot := rfl
private theorem scaleMeas (n : Nat) (c : Cost) : (Cost.scale n c).meas = n * c.meas := rfl

private theorem formT (m : Nat) : (iqftForm m).t = 2 * (m - 1) := rfl
private theorem formToff (m : Nat) : (iqftForm m).toff = 0 := rfl
private theorem formCliff (m : Nat) : (iqftForm m).cliff = m * (m - 1) := rfl
private theorem formRot (m : Nat) : (iqftForm m).rot = (m - 1) * (m - 2) := rfl
private theorem formMeas (m : Nat) : (iqftForm m).meas = 0 := rfl

/-- Two pointwise-equal fold bodies fold to the same cost. -/
private theorem foldCostPointwise (l : List Nat) (f g : Nat → Cost) (init : Cost)
    (h : ∀ k, f k = g k) :
    l.foldl (fun acc k => acc + f k) init = l.foldl (fun acc k => acc + g k) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih => simp only [List.foldl_cons, h a, ih]

/-- A fold whose body is `f k + c` splits into the fold of `f` plus `n` copies of `c`.  This is
    what separates the IQFT ladder from the one Hadamard per ladder row. -/
private theorem foldAddSplit (n : Nat) (f : Nat → Cost) (c : Cost) :
    (List.range n).foldl (fun acc k => acc + (f k + c)) ({} : Cost)
      = (List.range n).foldl (fun acc k => acc + f k) ({} : Cost) + Cost.scale n c := by
  induction n with
  | zero => refine costEqF ?_ ?_ ?_ ?_ ?_ <;> simp [Cost.scale]
  | succ p ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih, cost_scale_succ]
      refine costEqF ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega

/-! ## §1.  The papers' point, and its legality  [R1 · ctrl-4]

`bits = 2049` is what `CircuitSizing(N, bits)` (`Shor.prog:24`, decoded as `2·N ≤ 2^bits`)
forces for an `N` just under `2^2048`; `m = 2·bits − 2 = 4096`; `rec = m + 4·bits + 3 = 12295` is
the minimum the parsed `requires` admits; `dim = rec + m + m = 20487`.

The `(N, a, ainv)` triple is a real inhabitant, not a placeholder: `N = 2^2047 + 1` is odd and
`> 1`, `a = 2`, `ainv = 2^2046 + 1`, and `2·ainv = N + 1`, so `a·ainv ≡ 1 (mod N)` while
`a % N = 2 ≠ 1`.  Nothing here is `decide`d on a 2048-bit literal: every step is the exponent
shape (`Nat.pow_succ` / `Nat.pow_add`) plus `omega`. -/

/-- **The papers' point (RSA-2048).** -/
def rsaPoint : ShorPt := ⟨4096, 2049, 2 ^ 2047 + 1, 2, 2 ^ 2046 + 1, 12295⟩

/-- `2^2047 = 2·2^2046` — the one exponent identity the inhabitant rests on. -/
theorem rsa_pow_split : (2 : Nat) ^ 2047 = 2 * 2 ^ 2046 := by
  rw [show (2047 : Nat) = 2046 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]

/-- `2^2049 = 4·2^2047` — the modulus-fits half. -/
theorem rsa_pow_split_hi : (2 : Nat) ^ 2049 = 2 ^ 2047 * 4 := by
  rw [show (2049 : Nat) = 2047 + 2 from rfl, Nat.pow_add]

/-- The papers' modulus is odd — not a conjunct of the parsed `requires`, and the extra hypothesis
    every refined-floor statement at this point must carry (`FloorR.lean`'s `floorR_needs_N_odd`
    exhibits a legal even point where the refined floor is not a floor). -/
theorem rsaPoint_N_odd : rsaPoint.N % 2 = 1 := two_pow_succ_add_one_odd 2046

/-- The papers' modulus is `> 1`. -/
theorem rsaPoint_N_gt_one : 1 < rsaPoint.N := by
  have h : (1 : Nat) ≤ 2 ^ 2047 := Nat.one_le_two_pow
  show 1 < 2 ^ 2047 + 1
  omega

/-- **[R1 · CTRL-4] The papers' point is legal** — it satisfies, conjunct for conjunct, the ℕ
    consequent `RequiresDecode.shCons_decode` reads back from the artifact's own `requires`
    (`ShorPt.legalAt`, `FormalRV/Audit/Textbook/Resource/Logical/SystemBounds/Parse.lean`, tied to the parse by `legalAt_of_holds`).

    The witness for the inverse is `2^2046 + 1`, so this is an inhabitant and not a vacuous
    `N = 0` point: `a * ainv = 2^2047 + 2 = N + 1 ≡ 1 (mod N)` and `a % N = 2 ≠ 1`. -/
theorem rsaPoint_legal : rsaPoint.legalAt 20487 := by
  have hpos : (1 : Nat) ≤ 2 ^ 2047 := Nat.one_le_two_pow
  have hsplit : (2 : Nat) ^ 2047 = 2 * 2 ^ 2046 := rsa_pow_split
  have hhi : (2 : Nat) ^ 2049 = 2 ^ 2047 * 4 := rsa_pow_split_hi
  show 0 < 4096 ∧ 1 ≤ 2049 ∧ 2 * (2 ^ 2047 + 1) ≤ 2 ^ 2049
      ∧ (2 * (2 ^ 2046 + 1)) % (2 ^ 2047 + 1) = 1
      ∧ 4096 + 4 * 2049 + 3 ≤ 12295 ∧ 12295 + 4096 + 4096 ≤ 20487
      ∧ 2 % (2 ^ 2047 + 1) ≠ 1
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · -- 2 · (2^2047 + 1) ≤ 2^2049
    omega
  · -- (2 · (2^2046 + 1)) % (2^2047 + 1) = 1
    have hsum : 2 * (2 ^ 2046 + 1) = (2 ^ 2047 + 1) + 1 := by omega
    rw [hsum, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  · -- 2 % (2^2047 + 1) ≠ 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.rsaPoint_legal

/-- The point's environment, in the artifact's own variable order. -/
def rsaEnv : VarEnv := rsaPoint.env

/-- The environment is `shorEnv` at the six parameters — a `rfl` pin so that no downstream reader
    has to trust the `ShorPt.env` projection. -/
theorem rsaEnv_eq :
    rsaEnv = shorEnv 4096 2049 (2 ^ 2047 + 1) 2 (2 ^ 2046 + 1) 12295 := rfl

/-! ## §2.  The splice — replacing one node by an equal-valued index-free one

`substND` descends through `add` and `iteE` only; it never enters a loop body, so the
`readsVarNP` test inside `evalB`'s `sum` arm is never disturbed and the substitution lemmas below
need no side condition about it.  That this is enough to reach the ladder is not assumed — it is
`ladder_node_occurs_once` (`decide` over the parsed expression). -/

deriving instance DecidableEq for CostExpr

/-- **The parse's `qftInv` rows node** — `Σ i<m ( Σ s<i crz(i−s) + H )`, `Shor.prog:432-435`.
    This is the first summand of `IqftLadder.iqftGadgetExpr (.var "m")`, written out so that it can
    be compared for syntactic equality against sub-terms of `shCE`. -/
def rowsNode : CostExpr :=
  .sum "i" (.lit 0) (.var "m")
    (.add (.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s"))))
          (.lit { cliff := 1 }))

/-- **The same value, index-free.**  Every `sum` here has a body that does not read its own binder,
    so `evalB`/`evalFloorR` collapse all three to `Cost.scale`:
    `t = 2(m−1)`, `rot = (m−1)(m−2)`, `cliff = m(m−1) + m = m²` — i.e. `iqftForm m` plus the one
    Hadamard per ladder row.  The binders are `z1`/`z2` precisely so that they cannot collide with
    the artifact's own `m`/`i`/`s`. -/
def rowsClosed : CostExpr :=
  .add (.sum "z1" (.lit 0) (.sub (.var "m") (.lit 1)) (.lit { t := 2 }))
    (.add (.sum "z1" (.lit 0) (.sub (.var "m") (.lit 1))
            (.sum "z2" (.lit 0) (.sub (.var "m") (.lit 2)) (.lit { rot := 1 })))
          (.sum "z1" (.lit 0) (.var "m")
            (.sum "z2" (.lit 0) (.var "m") (.lit { cliff := 1 }))))

/-- Replace every sub-term syntactically equal to `old` by `new`, descending through `add` and
    `iteE` only. -/
def substND (old new : CostExpr) : CostExpr → CostExpr
  | .lit c          => if CostExpr.lit c = old then new else .lit c
  | .rzAt k         => if CostExpr.rzAt k = old then new else .rzAt k
  | .crzAt k        => if CostExpr.crzAt k = old then new else .crzAt k
  | .add a b        => if CostExpr.add a b = old then new
                       else .add (substND old new a) (substND old new b)
  | .iteE p a b     => if CostExpr.iteE p a b = old then new
                       else .iteE p (substND old new a) (substND old new b)
  | .sum v lo hi b  => if CostExpr.sum v lo hi b = old then new else .sum v lo hi b
  | .sumDown v hi b => if CostExpr.sumDown v hi b = old then new else .sumDown v hi b

/-- How many sub-terms `substND` would reach and rewrite. -/
def countND (old : CostExpr) : CostExpr → Nat
  | .lit c          => if CostExpr.lit c = old then 1 else 0
  | .rzAt k         => if CostExpr.rzAt k = old then 1 else 0
  | .crzAt k        => if CostExpr.crzAt k = old then 1 else 0
  | .add a b        => if CostExpr.add a b = old then 1
                       else countND old a + countND old b
  | .iteE p a b     => if CostExpr.iteE p a b = old then 1
                       else countND old a + countND old b
  | .sum v lo hi b  => if CostExpr.sum v lo hi b = old then 1 else 0
  | .sumDown v hi b => if CostExpr.sumDown v hi b = old then 1 else 0

/-- **The substitution is sound for `evalB`** (hence for `evalCeil` and `evalFloor`), for any
    combiner, given only that the replaced node has the replacement's value at every environment.
    Nothing is assumed about where the node sits. -/
theorem evalB_substND (comb : Cost → Cost → Cost) (old new : CostExpr)
    (hval : ∀ (env : VarEnv) (aenv : ArrEnv), old.evalB comb env aenv = new.evalB comb env aenv) :
    ∀ (e : CostExpr) (env : VarEnv) (aenv : ArrEnv),
      e.evalB comb env aenv = (substND old new e).evalB comb env aenv := by
  intro e
  induction e with
  | lit c =>
      intro env aenv
      by_cases h : CostExpr.lit c = old
      · have hs : substND old new (CostExpr.lit c) = new := by simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.lit c) = CostExpr.lit c := by
          simp only [substND, ite_eq_right h]
        rw [hs]
  | rzAt k =>
      intro env aenv
      by_cases h : CostExpr.rzAt k = old
      · have hs : substND old new (CostExpr.rzAt k) = new := by simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.rzAt k) = CostExpr.rzAt k := by
          simp only [substND, ite_eq_right h]
        rw [hs]
  | crzAt k =>
      intro env aenv
      by_cases h : CostExpr.crzAt k = old
      · have hs : substND old new (CostExpr.crzAt k) = new := by simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.crzAt k) = CostExpr.crzAt k := by
          simp only [substND, ite_eq_right h]
        rw [hs]
  | add a b iha ihb =>
      intro env aenv
      by_cases h : CostExpr.add a b = old
      · have hs : substND old new (CostExpr.add a b) = new := by simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.add a b)
            = CostExpr.add (substND old new a) (substND old new b) := by
          simp only [substND, ite_eq_right h]
        rw [hs]
        show a.evalB comb env aenv + b.evalB comb env aenv
            = (substND old new a).evalB comb env aenv + (substND old new b).evalB comb env aenv
        rw [iha env aenv, ihb env aenv]
  | iteE p a b iha ihb =>
      intro env aenv
      by_cases h : CostExpr.iteE p a b = old
      · have hs : substND old new (CostExpr.iteE p a b) = new := by simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.iteE p a b)
            = CostExpr.iteE p (substND old new a) (substND old new b) := by
          simp only [substND, ite_eq_right h]
        rw [hs]
        show comb (a.evalB comb env aenv) (b.evalB comb env aenv)
            = comb ((substND old new a).evalB comb env aenv)
                   ((substND old new b).evalB comb env aenv)
        rw [iha env aenv, ihb env aenv]
  | sum v lo hi b ih =>
      intro env aenv
      by_cases h : CostExpr.sum v lo hi b = old
      · have hs : substND old new (CostExpr.sum v lo hi b) = new := by
          simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.sum v lo hi b) = CostExpr.sum v lo hi b := by
          simp only [substND, ite_eq_right h]
        rw [hs]
  | sumDown v hi b ih =>
      intro env aenv
      by_cases h : CostExpr.sumDown v hi b = old
      · have hs : substND old new (CostExpr.sumDown v hi b) = new := by
          simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.sumDown v hi b) = CostExpr.sumDown v hi b := by
          simp only [substND, ite_eq_right h]
        rw [hs]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.evalB_substND

/-- **The substitution is sound for `evalFloorR`** — same statement, the refined-floor evaluator.
    (`evalFloorR` differs from `evalB` only in the `iteE` arm, which this proof does not touch.) -/
theorem evalFloorR_substND (old new : CostExpr)
    (hval : ∀ (env : VarEnv) (aenv : ArrEnv), old.evalFloorR env aenv = new.evalFloorR env aenv) :
    ∀ (e : CostExpr) (env : VarEnv) (aenv : ArrEnv),
      e.evalFloorR env aenv = (substND old new e).evalFloorR env aenv := by
  intro e
  induction e with
  | lit c =>
      intro env aenv
      by_cases h : CostExpr.lit c = old
      · have hs : substND old new (CostExpr.lit c) = new := by simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.lit c) = CostExpr.lit c := by
          simp only [substND, ite_eq_right h]
        rw [hs]
  | rzAt k =>
      intro env aenv
      by_cases h : CostExpr.rzAt k = old
      · have hs : substND old new (CostExpr.rzAt k) = new := by simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.rzAt k) = CostExpr.rzAt k := by
          simp only [substND, ite_eq_right h]
        rw [hs]
  | crzAt k =>
      intro env aenv
      by_cases h : CostExpr.crzAt k = old
      · have hs : substND old new (CostExpr.crzAt k) = new := by simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.crzAt k) = CostExpr.crzAt k := by
          simp only [substND, ite_eq_right h]
        rw [hs]
  | add a b iha ihb =>
      intro env aenv
      by_cases h : CostExpr.add a b = old
      · have hs : substND old new (CostExpr.add a b) = new := by simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.add a b)
            = CostExpr.add (substND old new a) (substND old new b) := by
          simp only [substND, ite_eq_right h]
        rw [hs]
        show a.evalFloorR env aenv + b.evalFloorR env aenv
            = (substND old new a).evalFloorR env aenv + (substND old new b).evalFloorR env aenv
        rw [iha env aenv, ihb env aenv]
  | iteE p a b iha ihb =>
      intro env aenv
      by_cases h : CostExpr.iteE p a b = old
      · have hs : substND old new (CostExpr.iteE p a b) = new := by simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.iteE p a b)
            = CostExpr.iteE p (substND old new a) (substND old new b) := by
          simp only [substND, ite_eq_right h]
        rw [hs]
        show p.floorCombine (a.evalFloorR env aenv) (b.evalFloorR env aenv)
            = p.floorCombine ((substND old new a).evalFloorR env aenv)
                             ((substND old new b).evalFloorR env aenv)
        rw [iha env aenv, ihb env aenv]
  | sum v lo hi b ih =>
      intro env aenv
      by_cases h : CostExpr.sum v lo hi b = old
      · have hs : substND old new (CostExpr.sum v lo hi b) = new := by
          simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.sum v lo hi b) = CostExpr.sum v lo hi b := by
          simp only [substND, ite_eq_right h]
        rw [hs]
  | sumDown v hi b ih =>
      intro env aenv
      by_cases h : CostExpr.sumDown v hi b = old
      · have hs : substND old new (CostExpr.sumDown v hi b) = new := by
          simp only [substND, ite_eq_left h]
        rw [hs, h]; exact hval env aenv
      · have hs : substND old new (CostExpr.sumDown v hi b) = CostExpr.sumDown v hi b := by
          simp only [substND, ite_eq_right h]
        rw [hs]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.evalFloorR_substND

/-! ## §3.  The rows node and its closed form are equal at every environment

This is where `iqft_ladder` (`∀ m`, by induction, `FormalRV/Audit/Textbook/Resource/Logical/SystemBounds/IqftLadder.lean`) enters.  The two
evaluators are treated separately because they are two definitions; the fold work is identical
and neither proof looks at a single parameter value. -/

/-- The inner `sum` node, at outer index `k`, is `iqftLadderCell k` under `evalB` — the same
    statement `IqftLadder.iqftInner_eval` makes for `CostExpr.eval`, for the bracketing evaluator.
    (No `iteE` occurs below this node, so `comb` is never consulted.) -/
private theorem innerCell_evalB (comb : Cost → Cost → Cost) (k : Nat) (env : VarEnv)
    (aenv : ArrEnv) :
    (CostExpr.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s")))).evalB
        comb (("i", k) :: env) aenv
      = iqftLadderCell k := by
  unfold iqftLadderCell iqftRowFold
  show (List.range _).foldl _ ({} : Cost) = _
  simp only [nexpr_eval, List.find?, Nat.sub_zero, Nat.zero_add]
  refine foldCostPointwise _ _ _ _ (fun s => ?_)
  rfl

/-- The same for the refined-floor evaluator. -/
private theorem innerCell_evalFloorR (k : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (CostExpr.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s")))).evalFloorR
        (("i", k) :: env) aenv
      = iqftLadderCell k := by
  unfold iqftLadderCell iqftRowFold
  show (List.range _).foldl _ ({} : Cost) = _
  simp only [nexpr_eval, List.find?, Nat.sub_zero, Nat.zero_add]
  refine foldCostPointwise _ _ _ _ (fun s => ?_)
  rfl

/-- The arithmetic identity behind the splice, stated once and used by both evaluators:
    the ladder fold plus one Hadamard per row is the three index-free products.
    `cliff` is where the two shapes differ: `m(m−1) + m = m²`. -/
private theorem ladderTotal (M : Nat) :
    iqftFold M + Cost.scale M { cliff := 1 }
      = Cost.scale (M - 1) { t := 2 }
        + (Cost.scale (M - 1) (Cost.scale (M - 2) { rot := 1 })
           + Cost.scale M (Cost.scale M { cliff := 1 })) := by
  rw [iqft_ladder M]
  refine costEqF ?_ ?_ ?_ ?_ ?_
  · simp only [addT, scaleT, formT]
    simp [Nat.mul_comm]
  · simp only [addToff, scaleToff, formToff]
    simp
  · simp only [addCliff, scaleCliff, formCliff]
    cases M with
    | zero => simp
    | succ j =>
        simp only [Nat.succ_sub_one]
        simp [Nat.mul_add]
  · simp only [addRot, scaleRot, formRot]
    simp
  · simp only [addMeas, scaleMeas, formMeas]
    simp

/-- **The rows node in closed form, `evalB`, every environment and every combiner.** -/
theorem rowsNode_evalB (comb : Cost → Cost → Cost) (env : VarEnv) (aenv : ArrEnv) :
    rowsNode.evalB comb env aenv = rowsClosed.evalB comb env aenv := by
  have hL : rowsNode.evalB comb env aenv
      = (List.range (GExpr.eval env aenv (.var "m"))).foldl
          (fun acc k => acc + ((CostExpr.sum "s" (.lit 0) (.var "i")
              (.crzAt (.sub (.var "i") (.var "s")))).evalB comb (("i", 0 + k) :: env) aenv
            + { cliff := 1 })) ({} : Cost) := rfl
  have hR : rowsClosed.evalB comb env aenv
      = Cost.scale (GExpr.eval env aenv (.var "m") - 1) { t := 2 }
        + (Cost.scale (GExpr.eval env aenv (.var "m") - 1)
             (Cost.scale (GExpr.eval env aenv (.var "m") - 2) { rot := 1 })
           + Cost.scale (GExpr.eval env aenv (.var "m"))
               (Cost.scale (GExpr.eval env aenv (.var "m")) { cliff := 1 })) := rfl
  have hpt : ∀ k : Nat,
      ((CostExpr.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s")))).evalB
          comb (("i", 0 + k) :: env) aenv + { cliff := 1 })
        = iqftLadderCell k + { cliff := 1 } := by
    intro k
    rw [Nat.zero_add, innerCell_evalB comb k env aenv]
  rw [hL, hR, foldCostPointwise _ _ _ _ hpt, foldAddSplit]
  exact ladderTotal _

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.rowsNode_evalB

/-- **The rows node in closed form, `evalFloorR`, every environment.** -/
theorem rowsNode_evalFloorR (env : VarEnv) (aenv : ArrEnv) :
    rowsNode.evalFloorR env aenv = rowsClosed.evalFloorR env aenv := by
  have hL : rowsNode.evalFloorR env aenv
      = (List.range (GExpr.eval env aenv (.var "m"))).foldl
          (fun acc k => acc + ((CostExpr.sum "s" (.lit 0) (.var "i")
              (.crzAt (.sub (.var "i") (.var "s")))).evalFloorR (("i", 0 + k) :: env) aenv
            + { cliff := 1 })) ({} : Cost) := rfl
  have hR : rowsClosed.evalFloorR env aenv
      = Cost.scale (GExpr.eval env aenv (.var "m") - 1) { t := 2 }
        + (Cost.scale (GExpr.eval env aenv (.var "m") - 1)
             (Cost.scale (GExpr.eval env aenv (.var "m") - 2) { rot := 1 })
           + Cost.scale (GExpr.eval env aenv (.var "m"))
               (Cost.scale (GExpr.eval env aenv (.var "m")) { cliff := 1 })) := rfl
  have hpt : ∀ k : Nat,
      ((CostExpr.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s")))).evalFloorR
          (("i", 0 + k) :: env) aenv + { cliff := 1 })
        = iqftLadderCell k + { cliff := 1 } := by
    intro k
    rw [Nat.zero_add, innerCell_evalFloorR k env aenv]
  rw [hL, hR, foldCostPointwise _ _ _ _ hpt, foldAddSplit]
  exact ladderTotal _

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.rowsNode_evalFloorR

/-! ## §4.  The spliced handles, and the control that the splice fires -/

/-- `shCE` with the one ladder node replaced.  This is not a redefinition of the cost of the
    program: `shCE_ceil_eq` / `shCE_floorR_eq` below prove the two evaluate identically at every
    environment, and every headline is stated over `shCE`. -/
def shCEspliced : CostExpr := substND rowsNode rowsClosed shCE

/-- the same for the control-eliminated handle. -/
def shCEfreeSpliced : CostExpr := substND rowsNode rowsClosed shCEfree

/-- **The splice fires, exactly once, in each handle.**  Had the artifact's ladder node differed
    from `rowsNode` by one character, `substND` would be the identity, this theorem would be `0 = 1`
    and the file would fail — rather than the RSA `decide` below silently falling back to the
    8.4 × 10⁶-step fold and blowing the wall budget. -/
theorem ladder_node_occurs_once :
    countND rowsNode shCE = 1 ∧ countND rowsNode shCEfree = 1 := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.ladder_node_occurs_once

/-- and the substitution is not the identity on the expression. -/
theorem splice_changes_the_expression :
    shCEspliced ≠ shCE ∧ shCEfreeSpliced ≠ shCEfree := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.splice_changes_the_expression

/-- the spliced expression has the same ceiling as the parse's own, at every environment. -/
theorem shCE_ceil_eq (env : VarEnv) (aenv : ArrEnv) :
    shCE.evalCeil env aenv = shCEspliced.evalCeil env aenv :=
  evalB_substND Cost.max rowsNode rowsClosed (rowsNode_evalB Cost.max) shCE env aenv

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_ceil_eq

/-- the same for the refined floor. -/
theorem shCE_floorR_eq (env : VarEnv) (aenv : ArrEnv) :
    shCE.evalFloorR env aenv = shCEspliced.evalFloorR env aenv :=
  evalFloorR_substND rowsNode rowsClosed rowsNode_evalFloorR shCE env aenv

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_floorR_eq

/-- control-free ceiling. -/
theorem shCEfree_ceil_eq (env : VarEnv) (aenv : ArrEnv) :
    shCEfree.evalCeil env aenv = shCEfreeSpliced.evalCeil env aenv :=
  evalB_substND Cost.max rowsNode rowsClosed (rowsNode_evalB Cost.max) shCEfree env aenv

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEfree_ceil_eq

/-- control-free refined floor. -/
theorem shCEfree_floorR_eq (env : VarEnv) (aenv : ArrEnv) :
    shCEfree.evalFloorR env aenv = shCEfreeSpliced.evalFloorR env aenv :=
  evalFloorR_substND rowsNode rowsClosed rowsNode_evalFloorR shCEfree env aenv

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEfree_floorR_eq

/-! ## §5.  The papers'-point pins  [R2 · R3 · R4]

Each is an equation about an evaluator of the parsed cost expression at the RSA environment.  The
route is: rewrite by the splice equation of §4 (a theorem, `∀ env`), then `decide` the resulting
index-free arithmetic.  Nothing here evaluates the 8.4 × 10⁶-term ladder fold. -/

/-- **[R2] The ceiling at RSA-2048.**  `t = 1.6854 × 10¹³`, `toff = 2.4077 × 10¹²`. -/
theorem shCE_ceil_rsa :
    shCE.evalCeil rsaEnv [] =
      { t := 16853598728190, toff := 2407656960000, cliff := 5021438736384,
        rot := 9905287450626, meas := 4096 } := by
  rw [shCE_ceil_eq]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_ceil_rsa

/-- **[R3] The refined floor at RSA-2048.**  91.4 % of the ceiling on `t`. -/
theorem shCE_floorR_rsa :
    shCE.evalFloorR rsaEnv [] =
      { t := 15409080086526, toff := 2201297154048, cliff := 4952652134400,
        rot := 9905287450626, meas := 4096 } := by
  rw [shCE_floorR_eq]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_floorR_rsa

/-- **[R4] The control-eliminated ceiling at RSA-2048.**  This is the handle every magic-state
    demand reads (design §D.3): its `rot` is `1.6765 × 10⁷` — the IQFT ladder alone — against the
    control-full `9.9053 × 10¹²` ABC phantom. -/
theorem shCEfree_ceil_rsa :
    shCEfree.evalCeil rsaEnv [] =
      { t := 11075524161534, toff := 1582217736192, cliff := 68803409920,
        rot := 16764930, meas := 4096 } := by
  rw [shCEfree_ceil_eq]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEfree_ceil_rsa

/-- **[R4] The control-eliminated refined floor at RSA-2048.** -/
theorem shCEfree_floorR_rsa :
    shCEfree.evalFloorR rsaEnv [] =
      { t := 9631005519870, toff := 1375857930240, cliff := 16807936,
        rot := 16764930, meas := 4096 } := by
  rw [shCEfree_floorR_eq]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCEfree_floorR_rsa

/-! ### §5b.  What makes the two numbers a bracket on the parse's exact cost

`eval_le_evalCeil` is unconditional.  The floor side is not: it needs `zeroTestsFalse` at this
environment, which `FloorR.floorR_le_eval_at_rsa_shaped_points` discharges from `N` odd, `N > 1`
and `a`, `ainv` units mod `N` — the RSA point's `N = 2^2047 + 1` supplies all four.  `N` odd is
not a conjunct of the parsed `requires` (`FloorR.floorR_needs_N_odd` exhibits a legal even point
where the refined floor is not a floor), so it is named here as an extra hypothesis of the lower
side and nowhere hidden. -/

/-- `shCE` and `FloorR`'s `shCEparse` are the same parse, character for character. -/
theorem shCE_eq_shCEparse : shCE = shCEparse := rfl

/-- **The two-sided bracket on the parse's exact cost at RSA-2048.**  The exact cost
    `shCE.eval rsaEnv []` is not computable at this size (it would need `a^(2^4095) mod N`); this
    theorem brackets it between two numbers that are computed, with no evaluation of it.

    Lower side: `floorR_le_eval_at_rsa_shaped_points 2046 4096 2049 12295` — whose hypotheses are
    discharged from the shape of `(N, a, ainv) = (2^2047+1, 2, 2^2046+1)`, `N` odd included.
    Upper side: `eval_le_evalCeil`, unconditional. -/
theorem shCE_sandwich_rsa :
    Cost.le { t := 15409080086526, toff := 2201297154048, cliff := 4952652134400,
              rot := 9905287450626, meas := 4096 } (shCE.eval rsaEnv [])
    ∧ Cost.le (shCE.eval rsaEnv [])
        { t := 16853598728190, toff := 2407656960000, cliff := 5021438736384,
          rot := 9905287450626, meas := 4096 } := by
  constructor
  · have hlo := floorR_le_eval_at_rsa_shaped_points 2046 4096 2049 12295
    rw [← shCE_eq_shCEparse] at hlo
    rw [← shCE_floorR_rsa]
    exact hlo
  · have hhi := eval_le_evalCeil shCE rsaEnv []
    rw [← shCE_ceil_rsa]
    exact hhi

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_sandwich_rsa

/-- the bracket is non-degenerate at RSA: the floor is strictly below the ceiling on every
    column that is not identically the same lowering (`rot` and `meas` coincide by construction —
    the ABC phantom and the `m` final measurements have no branch to widen). -/
theorem floorR_lt_ceil_rsa :
    (shCE.evalFloorR rsaEnv []).t < (shCE.evalCeil rsaEnv []).t
    ∧ (shCE.evalFloorR rsaEnv []).toff < (shCE.evalCeil rsaEnv []).toff
    ∧ (shCE.evalFloorR rsaEnv []).cliff < (shCE.evalCeil rsaEnv []).cliff := by
  rw [shCE_floorR_rsa, shCE_ceil_rsa]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_lt_ceil_rsa

/-! ## §6.  The calibration and the gap gate  [R5 · ctrl-12 · R6] -/

/-- GE2021's own reported Toffoli count for RSA-2048 — the literal already in the tree at
    `Audit/Gidney2025/SystemZones.lean:99` (`gidney2025_vs_ge2021_toffoli`). -/
def ge2021ToffoliReported : Nat := 2_700_000_000

/-- **[R5 · CTRL-12] The 891× algorithmic factor.**  Vanilla schoolbook controlled modular
    multiplication against GE2021's windowed construction, at the same `N`: the ratio is pinned to
    `[891, 892)`.  This is a property of `Shor.prog`, not of either machine model — it is the
    factor that must be quoted whenever this lane's runtime is compared with GE2021's 8 h, and it
    is printed beside the calibration in §7 so that nobody can read the calibration as a statement
    about this program. -/
theorem vanilla_toff_vs_ge2021 :
    891 * ge2021ToffoliReported ≤ (shCE.evalCeil rsaEnv []).toff
    ∧ (shCE.evalCeil rsaEnv []).toff < 892 * ge2021ToffoliReported := by
  rw [shCE_ceil_rsa]
  exact ⟨by norm_num [ge2021ToffoliReported], by norm_num [ge2021ToffoliReported]⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.vanilla_toff_vs_ge2021

/-- **[R6] The ≤ 10 % gap gate.**  The refined floor is within 10 % of the ceiling on the `t`
    column: `(ceil.t − floorR.t)·100 ≤ 10·ceil.t` (measured 8.57 %).  A floor more than 10 % below
    the ceiling — the unconditional `evalFloor`, for instance, at `t = 5.3 × 10⁸` — fails this and
    fails the build.  It is the design's §H R3 control: a floor that is `min` of everything makes
    `lower ≤ upper` unfalsifiable. -/
theorem ceil_floor_gap_rsa :
    ((shCE.evalCeil rsaEnv []).t - (shCE.evalFloorR rsaEnv []).t) * 100
      ≤ 10 * (shCE.evalCeil rsaEnv []).t := by
  rw [shCE_ceil_rsa, shCE_floorR_rsa]
  norm_num

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.ceil_floor_gap_rsa

/-- **The gate has teeth.**  The same 10 % gate is false for the control-eliminated pair, whose
    gap is 13.04 % — so `ceil_floor_gap_rsa` is a measurement of this bracket and not a
    tautology about any two numbers this lane could produce.  (The control-free bracket is
    correspondingly stated with its own honest constant below.) -/
theorem ten_percent_gate_refuted_on_the_control_free_pair :
    ¬ (((shCEfree.evalCeil rsaEnv []).t - (shCEfree.evalFloorR rsaEnv []).t) * 100
        ≤ 10 * (shCEfree.evalCeil rsaEnv []).t) := by
  rw [shCEfree_ceil_rsa, shCEfree_floorR_rsa]
  norm_num

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.ten_percent_gate_refuted_on_the_control_free_pair

/-- the control-free bracket's honest gap: 14 %, not 10 %. -/
theorem ceil_floor_gap_rsa_control_free :
    ((shCEfree.evalCeil rsaEnv []).t - (shCEfree.evalFloorR rsaEnv []).t) * 100
      ≤ 14 * (shCEfree.evalCeil rsaEnv []).t := by
  rw [shCEfree_ceil_rsa, shCEfree_floorR_rsa]
  norm_num

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.ceil_floor_gap_rsa_control_free

/-! ## §6b.  §G.4 — the ceiling does not read `N`, `a`, `ainv`

`N`, `a`, `ainv` occur in `shCE` only inside `GPred` positions, and `evalB` never evaluates a
predicate — that is what makes the ceiling a worst case over the data-dependent `popc` terms
rather than a value at one datum.  Stated as a theorem (design §G.4 asks for a `#guard`; the
`#guard` is in §7 as well). -/

/-- the ceiling at the RSA point is unchanged when `N`, `a`, `ainv` are all set to `0`. -/
theorem shCE_ceil_independent_of_N_a_ainv_rsa :
    shCE.evalCeil (shorEnv 4096 2049 0 0 0 12295) [] = shCE.evalCeil rsaEnv [] := by
  rw [shCE_ceil_rsa, shCE_ceil_eq]
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_ceil_independent_of_N_a_ainv_rsa

/-- **And so is the refined floor — A claim this file once made the other way round, and the
    kernel refuted.**  The first draft of this section asserted
    `shCE.evalFloorR (shorEnv 4096 2049 0 0 0 12295) [] ≠ shCE.evalFloorR rsaEnv []` — "the refined
    floor resolves the two `isZero` guards, so it must move when `N`, `a`, `ainv` move".  `decide`
    proved that proposition false.  The reason is that at `m = 4096` both guards land on the same
    arm at both points: at the RSA point because `a = 2` is a unit modulo the odd `N`, and at
    `N = a = ainv = 0` because `FloorR`'s guard arms coincide there too.  So the refined floor at
    RSA scale is `N`/`a`/`ainv`-independent as well, and the R3 number does not silently depend on
    the fact that `2^2047 + 1` is not a real RSA modulus.

    This is not a licence to read `evalFloorR` as guard-blind in general: `FloorR.floorR_needs_N_odd`
    exhibits a legal point (`⟨4, 3, 4, 3, 3, 19⟩`) where the refined floor is not below the exact
    cost, i.e. where the modulus does matter.  The discriminating control for "the refinement is
    worth something" is `floorR_beats_unconditional_floor_rsa` below, not this equation. -/
theorem shCE_floorR_independent_of_N_a_ainv_rsa :
    shCE.evalFloorR (shorEnv 4096 2049 0 0 0 12295) [] = shCE.evalFloorR rsaEnv [] := by
  rw [shCE_floorR_rsa, shCE_floorR_eq]
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_floorR_independent_of_N_a_ainv_rsa

/-- the unconditional floor of the parse, spliced — same `evalB` substitution at `Cost.min`. -/
theorem shCE_floor_eq (env : VarEnv) (aenv : ArrEnv) :
    shCE.evalFloor env aenv = shCEspliced.evalFloor env aenv :=
  evalB_substND Cost.min rowsNode rowsClosed (rowsNode_evalB Cost.min) shCE env aenv

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.shCE_floor_eq

/-- **The refinement is worth four orders of magnitude — the control that the two floors are
    not the same object.**  The unconditional `evalFloor` (every `iteE` narrowed to the per-field
    minimum, so every data-dependent `popc` arm read as zero) gives `t = 528 748 542` at the RSA
    point; the refined floor gives `t = 15 409 080 086 526`, more than `29 000×` larger.  Had
    `evalFloorR` degenerated to `evalFloor` — the design's §H R3 vacuity mode, a floor that is `min`
    of everything and makes `lower ≤ upper` unfalsifiable — this theorem would be false. -/
theorem floorR_beats_unconditional_floor_rsa :
    (shCE.evalFloor rsaEnv []).t * 29000 < (shCE.evalFloorR rsaEnv []).t := by
  rw [shCE_floor_eq, shCE_floorR_rsa]
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.floorR_beats_unconditional_floor_rsa

/-! ## §7.  Computed, not verified

Everything below is `#eval` / `#guard` — "compiles and counts", not a kernel theorem.  The
sensitivity rows of design §D.2/§R10 are here: one line per constant swap, so that a reader can
see what a constant is worth before any proof is re-run.  `magicSupplyUs F n = ⌈n / F.count⌉ ·
F.periodUs` (`QEC/.../ResourceLayers.lean:294`) is reproduced as `supplyUs` rather than imported,
because this module deliberately does not depend on the machine-model files (`Model.lean` is
W1-T4's, and the code instances are W3-T14/T15's). -/

/-- the supply time of `n` magic states from `count` factories of period `periodUs`, exactly
    `ResourceLayers.magicSupplyUs`'s formula.  Computed use only. -/
def supplyUs (count periodUs n : Nat) : Nat := ((n + count - 1) / count) * periodUs

-- §G.4's independence pin, in the form the design asks for.
#guard shCE.evalCeil (shorEnv 4096 2049 0 0 0 12295) [] == shCE.evalCeil rsaEnv []

-- CTRL-12 — the Toffoli ratio, printed beside the calibration.
#eval (shCE.evalCeil rsaEnv []).toff / ge2021ToffoliReported          -- 891

#guard (shCE.evalCeil rsaEnv []).toff / ge2021ToffoliReported == 891

-- the four pinned vectors, printed.
#eval shCE.evalCeil rsaEnv []
#eval shCE.evalFloorR rsaEnv []
#eval shCEfree.evalCeil rsaEnv []
#eval shCEfree.evalFloorR rsaEnv []

-- the unconditional floor at the same point — design §H R3's "meaningless number": `t = 5.3 × 10⁸`
-- against a ceiling of `1.69 × 10¹³`, a ratio of ≈ 3 × 10⁴.  It is printed so the reader can see
-- what the refined floor bought.
#eval shCEspliced.evalFloor rsaEnv []

-- percentage gaps: refined floor as a percentage of the ceiling, control-full then
-- control-free.
#eval ((shCE.evalFloorR rsaEnv []).t * 100) / (shCE.evalCeil rsaEnv []).t        -- 91
#eval ((shCEfree.evalFloorR rsaEnv []).t * 100) / (shCEfree.evalCeil rsaEnv []).t -- 86

/-! ### §7b.  Sensitivity rows (design §D.2 and §H R10) — one `#eval` per constant swap

The magic-supply time at the RSA point under each factory reading.  Demand is the control-free
ceiling's `t + rot` (design §D.3, headline row).  Each row differs from the one above it by one
constant, and the constant is named in the comment.  These are arithmetic, not architecture:
they price a supply, not a runtime, and no theorem below depends on them. -/

-- the headline magic demand (control-free ceiling, `t + rot`).
#eval (shCEfree.evalCeil rsaEnv []).t + (shCEfree.evalCeil rsaEnv []).rot

-- surface d = 27, `cultivationT 1 28`: 28 cultivation patches, period 5 µs.  [headline]
#eval supplyUs 28 5 ((shCEfree.evalCeil rsaEnv []).t + (shCEfree.evalCeil rsaEnv []).rot)

-- SWAP `count` 28 → 1 (one patch): 28×.
#eval supplyUs 1 5 ((shCEfree.evalCeil rsaEnv []).t + (shCEfree.evalCeil rsaEnv []).rot)

-- SWAP `periodUs` 5 → 5000 (`t_spec_qianxu`'s µs reading of the same 73-qubit patch): 1000×.
#eval supplyUs 28 5000 ((shCEfree.evalCeil rsaEnv []).t + (shCEfree.evalCeil rsaEnv []).rot)

-- three-LP lp20 headline, `cultivationT 1000 1`: one factory, 5000 µs per state.
#eval supplyUs 1 5000 ((shCEfree.evalCeil rsaEnv []).t + (shCEfree.evalCeil rsaEnv []).rot)

-- SWAP the LP `count` 1 → 10 (10 cultivation patches in the 2565-site zone).
#eval supplyUs 10 5000 ((shCEfree.evalCeil rsaEnv []).t + (shCEfree.evalCeil rsaEnv []).rot)

-- SWAP the LP `periodUs` 5000 → 12000 (`lp_factory_window_us`, the CainXu zone's window).
#eval supplyUs 1 12000 ((shCEfree.evalCeil rsaEnv []).t + (shCEfree.evalCeil rsaEnv []).rot)

-- SWAP the demand column: GE2021's CCZ bank reads `toff` of the control-full ceiling instead
-- (design §D.3, second reading), at the bank's own 135 µs / 28 factories.
#eval supplyUs 28 135 (shCE.evalCeil rsaEnv []).toff

-- SWAP the demand to the ABC reading `t + κ·rot` at κ = 1 on the control-full handle — the
-- inflated column design §H R2 bars from every headline (4.5× the control-free demand).
#eval (shCE.evalCeil rsaEnv []).t + (shCE.evalCeil rsaEnv []).rot

-- SWAP `bits` 2049 → 2048 (the probe's illegal-but-tempting value): the design's §G.2 table.
-- This is the row that explains why this file's numbers differ from §G.2's.
#eval shCEspliced.evalCeil (shorEnv 4096 2048 (2 ^ 2047 + 1) 2 (2 ^ 2046 + 1) 12295) []

-- SWAP `m` 4096 → 4098 (`2·bits`, the other reading of the exponent register width).
#eval shCEspliced.evalCeil (shorEnv 4098 2049 (2 ^ 2047 + 1) 2 (2 ^ 2046 + 1) 12295) []

end FormalRV.Audit.Vanilla.SystemBounds
