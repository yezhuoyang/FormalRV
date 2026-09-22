/-
  FormalRV.Audit.Vanilla.SystemBounds.CostBounds
  ──────────────────────────────────────────────
  **★★★★★ §1 — THE ∀-PARAMETERS BRACKET ON A SYMBOLIC COST: `evalFloor ≤ eval ≤ evalCeil`.**

  ## WHAT THIS FILE IS
  `Circ.costSym` turns the PARSED Vanilla-Shor program into a `CostExpr` — a cost vector as an
  EXPRESSION in `m, bits, N, a, ainv, rec`.  Two of that expression's constructors cannot be
  evaluated without committing to the data: `iteE` branches on a `GPred` over the parameters (the
  `testBit`/`isZero` arms of the modular-exponentiation gadgets), and `sum`/`sumDown` fold over a
  range that is only known once the parameters are.  This file builds the two evaluators that
  bracket `CostExpr.eval` from both sides for EVERY environment, and proves the bracket:

  * `CostExpr.evalCeil` — every `iteE` is widened to the per-field `Cost.max` of BOTH arms; an
    index-free loop body is evaluated once and multiplied (`Cost.scale`) instead of folded.
  * `CostExpr.evalFloor` — the same, with `Cost.min`.
  * `eval_le_evalCeil` / `evalFloor_le_eval` — ∀ expression, ∀ environment, ∀ array environment.

  The `Cost.scale` collapse is what makes the papers' parameters reachable at all: `CostExpr.eval`
  unrolls `sum` through `List.range`, so a kernel `decide` at `m = 4096` is hours (measured:
  `scratchpad/design/probes/judge-feas-evalceil-kernel{,-256}.out`).  The collapse is SOUND only
  because the body is invariant under the binder, which is exactly what `readsVarNP` certifies and
  `evalB_congr_NP` turns into an equation.

  ## ⚠ WHY `readsVarNP` AND NOT `CostExpr.readsVar`
  `CostExpr.readsVar` (`Shor/Program/CostSym.lean:328`) counts a variable as read when it occurs in
  an `iteE` PREDICATE.  `evalCeil`/`evalFloor` never evaluate a predicate — they take `max`/`min` of
  both arms — so predicate positions are irrelevant to them, and using `readsVar` would refuse the
  `Cost.scale` collapse on every loop whose body contains a data-dependent branch (which is every
  modular-arithmetic loop in `50_Shor.prog`).  `readsVarNP` is `readsVar` with the predicate
  positions dropped ("NP" = **N**o **P**redicates).  It is also what makes the ceiling independent
  of `N`, `a`, `ainv`: those three only occur under `iteE`.
  Consequently `CostExpr.eval_congr` (`CostSymFast.lean:155`) is the SHAPE to mirror, **not** a
  lemma to reuse — its hypothesis is about `readsVar`, which is strictly stronger than what
  `evalB` needs.  `evalB_congr_NP` is the congruence for the weaker hypothesis.

  ## ⚠ WHY THE `GExpr` CONGRUENCE IS RE-PROVED HERE
  `FormalRV/Shor/Program/CostSymFast.lean` DOES NOT COMPILE in this working tree (2026-09-02):
  `GExpr` gained an `ifLt` constructor in an uncommitted edit to `FormalRV/QParam/GateLang.lean`
  and `GExpr.eval_congr`'s induction is missing that alternative
  (`CostSymFast.lean:75: Alternative 'ifLt' has not been provided`).  This file therefore imports
  only `Shor/Program/CostSym` and carries its own `GExpr.eval_congr_free`, which covers all ten
  `GExpr` constructors including `ifLt`.  It is a re-proof of a known statement, not a new model.

  ## WHAT IT READS
  * `FormalRV/Shor/Program/CostSym.lean` — `CostExpr` (`lit/add/sum/sumDown/rzAt/crzAt/iteE`),
    `CostExpr.eval` (:87), `CostExpr.readsVar` (:328), `Cost.scale` (:339).
  * `FormalRV/QParam/GateLang.lean` — `Cost` (:1691), `Cost.add` (:1704), `rzCost`/`crzCost`
    (:1817/:1826), `GExpr`/`GPred` and their evaluators.

  Nothing here mentions Vanilla Shor: every definition and theorem is `∀ CostExpr`, so
  `SystemBounds/IqftLadder.lean` (the closed form of the IQFT ladder) and `SystemBounds/FloorR.lean`
  (the refined floor under the coprimality hypotheses) build on it without a witness-specific
  detour.

  ## HOW TO VERIFY IT
  ```
  LEAN_NUM_THREADS=1 lake build FormalRV.Audit.Vanilla.SystemBounds.CostBounds
  ```
  Every headline is followed by `#verify_clean` (only `propext`, `Classical.choice`, `Quot.sound`).
  No `sorry`, no `axiom`, no `native_decide`, and no `#eval` is load-bearing.

  ## ⚠ ANTI-VACUITY — THE CEILING MUST ACTUALLY WIDEN, AND THE ORDER MUST ACTUALLY REFUSE
  `#verify_clean` cannot see vacuity.  A `Cost.le` that held of everything, or an `evalCeil` that
  simply agreed with `eval`, would pass every gate here and mean nothing.  §4 carries three
  KERNEL-CHECKED controls (not `#eval`s):
  * `bracketProbe_ceil_gt_eval` — on a two-armed `iteE` whose predicate is FALSE, `evalCeil`
    strictly exceeds `eval` on `t` (10 > 3): the `iteE` really is widened;
  * `bracketProbe_floor_lt_ceil` — and the floor is strictly below the ceiling, so the bracket has
    a non-empty interior;
  * `cost_le_refuses` — `Cost.le` REFUSES a pair that violates one field, so it is not `True`.
  The witness-point control the task register names
  (`shCE.evalCeil witnessPt.env [] ≠ shCE.eval witnessPt.env []`, 36546 ≠ 35370) is NOT in this
  file: `SystemBounds/Parse.lean` imports THIS module (task W2-T11 states the ceiling pins there),
  so importing it back would be a cycle.  It lives in `scratchpad/verify/T2_guard.lean`.
-/
import FormalRV.Shor.Program.CostSym
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.Program.GateLang

/-! ## §0. The cost order, and the two per-field combinators

`Cost` is a five-field record of `Nat`s.  Everything below is per field; nothing here ever unfolds
`Cost.add` inside a `simp` set together with `crzCost`, which is a measured non-terminating loop
(`scratchpad/design/probes/artifact-first_leaf_factor.out:75,78`).  The five projection lemmas
`cost_add_*` plus `omega` do the arithmetic instead. -/

/-- Two cost vectors agreeing field by field are equal. -/
private theorem cost_ext {a b : Cost} (ht : a.t = b.t) (hto : a.toff = b.toff)
    (hc : a.cliff = b.cliff) (hr : a.rot = b.rot) (hm : a.meas = b.meas) : a = b := by
  cases a; cases b; simp_all

@[simp] private theorem cost_add_t (a b : Cost) : (a + b).t = a.t + b.t := rfl
@[simp] private theorem cost_add_toff (a b : Cost) : (a + b).toff = a.toff + b.toff := rfl
@[simp] private theorem cost_add_cliff (a b : Cost) : (a + b).cliff = a.cliff + b.cliff := rfl
@[simp] private theorem cost_add_rot (a b : Cost) : (a + b).rot = a.rot + b.rot := rfl
@[simp] private theorem cost_add_meas (a b : Cost) : (a + b).meas = a.meas + b.meas := rfl

/-- **THE COST ORDER.**  Per field — a cost vector is below another exactly when every one of its
    five counters is.  Not a lattice-theoretic import: the five fields are independent tallies and
    the bracket is asserted of each separately. -/
def Cost.le (a b : Cost) : Prop :=
  a.t ≤ b.t ∧ a.toff ≤ b.toff ∧ a.cliff ≤ b.cliff ∧ a.rot ≤ b.rot ∧ a.meas ≤ b.meas

/-- `Cost.le` is decidable, so a sandwich at a concrete point is a `decide`. -/
instance Cost.decLe (a b : Cost) : Decidable (Cost.le a b) := by
  unfold Cost.le; infer_instance

theorem Cost.le_refl (a : Cost) : Cost.le a a := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem Cost.le_of_eq {a b : Cost} (h : a = b) : Cost.le a b := h ▸ Cost.le_refl a

theorem Cost.le_trans {a b c : Cost} (hab : Cost.le a b) (hbc : Cost.le b c) : Cost.le a c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hab
  obtain ⟨g1, g2, g3, g4, g5⟩ := hbc
  exact ⟨Nat.le_trans h1 g1, Nat.le_trans h2 g2, Nat.le_trans h3 g3, Nat.le_trans h4 g4,
    Nat.le_trans h5 g5⟩

theorem Cost.add_le_add {a b c d : Cost} (hab : Cost.le a b) (hcd : Cost.le c d) :
    Cost.le (a + c) (b + d) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hab
  obtain ⟨g1, g2, g3, g4, g5⟩ := hcd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cost_add_t, cost_add_toff, cost_add_cliff,
    cost_add_rot, cost_add_meas] <;> omega

/-- Per-field maximum — the CEILING combinator for an `iteE`. -/
def Cost.max (a b : Cost) : Cost :=
  { t := Nat.max a.t b.t, toff := Nat.max a.toff b.toff, cliff := Nat.max a.cliff b.cliff,
    rot := Nat.max a.rot b.rot, meas := Nat.max a.meas b.meas }

/-- Per-field minimum — the FLOOR combinator for an `iteE`. -/
def Cost.min (a b : Cost) : Cost :=
  { t := Nat.min a.t b.t, toff := Nat.min a.toff b.toff, cliff := Nat.min a.cliff b.cliff,
    rot := Nat.min a.rot b.rot, meas := Nat.min a.meas b.meas }

theorem Cost.le_max_left (a b : Cost) : Cost.le a (Cost.max a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.le_max_left _ _

theorem Cost.le_max_right (a b : Cost) : Cost.le b (Cost.max a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.le_max_right _ _

theorem Cost.min_le_left (a b : Cost) : Cost.le (Cost.min a b) a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.min_le_left _ _

theorem Cost.min_le_right (a b : Cost) : Cost.le (Cost.min a b) b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.min_le_right _ _

/-! ### §0a. `Cost.scale`, and the two fold lemmas the `sum` case rests on -/

private theorem cost_empty_add (c : Cost) : ({} : Cost) + c = c := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;> simp

private theorem cost_add_empty (c : Cost) : c + ({} : Cost) = c := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;> simp

private theorem cost_scale_zero (c : Cost) : Cost.scale 0 c = ({} : Cost) := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;> simp [Cost.scale]

private theorem cost_scale_succ (n : Nat) (c : Cost) :
    Cost.scale (n + 1) c = Cost.scale n c + c := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;> simp [Cost.scale, Nat.succ_mul]

/-- **THE SHARED FOLD-MONOTONICITY LEMMA.**  Two accumulating folds over the SAME list, whose
    summands are pointwise ordered and whose seeds are ordered, stay ordered.  This is the `sum`
    case of every bracket theorem below — in BOTH directions, since the hypothesis is symmetric in
    `f`/`g`. -/
theorem foldl_add_le (f g : Nat → Cost) (hfg : ∀ k, Cost.le (f k) (g k)) :
    ∀ (l : List Nat) (seed1 seed2 : Cost), Cost.le seed1 seed2 →
      Cost.le (l.foldl (fun acc k => acc + f k) seed1)
              (l.foldl (fun acc k => acc + g k) seed2) := by
  intro l
  induction l with
  | nil => intro seed1 seed2 h; simpa using h
  | cons k ks ih =>
      intro seed1 seed2 h
      simp only [List.foldl_cons]
      exact ih _ _ (Cost.add_le_add h (hfg k))

/-- A fold whose every summand is below `c` is below `seed + |l| · c` — the fold-to-`Cost.scale`
    collapse, ceiling direction. -/
theorem foldl_add_le_scale (f : Nat → Cost) (c : Cost) (hf : ∀ k, Cost.le (f k) c) :
    ∀ (l : List Nat) (seed : Cost),
      Cost.le (l.foldl (fun acc k => acc + f k) seed) (seed + Cost.scale l.length c) := by
  intro l
  induction l with
  | nil =>
      intro seed
      simp only [List.foldl_nil, List.length_nil, cost_scale_zero, cost_add_empty]
      exact Cost.le_refl _
  | cons k ks ih =>
      intro seed
      simp only [List.foldl_cons, List.length_cons]
      refine Cost.le_trans (ih (seed + f k)) ?_
      rw [cost_scale_succ]
      have hk := hf k
      revert hk
      generalize Cost.scale ks.length c = S
      intro hk
      obtain ⟨h1, h2, h3, h4, h5⟩ := hk
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cost_add_t, cost_add_toff, cost_add_cliff,
        cost_add_rot, cost_add_meas] <;> omega

/-- The dual: a fold whose every summand is above `c` is above `seed + |l| · c` — the collapse in
    the floor direction. -/
theorem scale_le_foldl_add (f : Nat → Cost) (c : Cost) (hf : ∀ k, Cost.le c (f k)) :
    ∀ (l : List Nat) (seed : Cost),
      Cost.le (seed + Cost.scale l.length c) (l.foldl (fun acc k => acc + f k) seed) := by
  intro l
  induction l with
  | nil =>
      intro seed
      simp only [List.foldl_nil, List.length_nil, cost_scale_zero, cost_add_empty]
      exact Cost.le_refl _
  | cons k ks ih =>
      intro seed
      simp only [List.foldl_cons, List.length_cons]
      refine Cost.le_trans ?_ (ih (seed + f k))
      rw [cost_scale_succ]
      have hk := hf k
      revert hk
      generalize Cost.scale ks.length c = S
      intro hk
      obtain ⟨h1, h2, h3, h4, h5⟩ := hk
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cost_add_t, cost_add_toff, cost_add_cliff,
        cost_add_rot, cost_add_meas] <;> omega

/-! ## §1. Environment agreement on the variables an expression READS

`GExpr.eval` looks a variable up by `List.find?`; `envLook` is that lookup named, so a congruence
hypothesis can talk about it.  Re-proved here because `CostSymFast.lean` does not compile in this
tree (see the banner). -/

/-- The lookup `GExpr.eval` performs for a `var`. -/
def envLook (env : VarEnv) (s : String) : Option Nat :=
  (env.find? (fun p => p.1 == s)).map (·.2)

theorem envLook_cons_self (w : String) (k : Nat) (env : VarEnv) :
    envLook ((w, k) :: env) w = some k := by
  simp [envLook, List.find?_cons]

theorem envLook_cons_ne {w s : String} (k : Nat) (env : VarEnv) (h : ¬ (w = s)) :
    envLook ((w, k) :: env) s = envLook env s := by
  simp [envLook, List.find?_cons, beq_iff_eq, h]

private theorem gexpr_eval_var (env : VarEnv) (aenv : ArrEnv) (s : String) :
    GExpr.eval env aenv (.var s) = (envLook env s).getD 0 := rfl

/-- **Two environments agreeing on every variable `e` reads give `e` the same value.**
    All ten `GExpr` constructors, `ifLt` included. -/
theorem GExpr.eval_congr_free (aenv : ArrEnv) :
    ∀ (e : GExpr) (env1 env2 : VarEnv),
      (∀ s, (e.freeVars []).contains s = true → envLook env1 s = envLook env2 s) →
      e.eval env1 aenv = e.eval env2 aenv := by
  intro e
  induction e with
  | var s =>
      intro env1 env2 h
      have hs := h s (by simp [FormalRV.Symbolic.NExpr.freeVars])
      simp [gexpr_eval_var, hs]
  | lit n => intro _ _ _; rfl
  | add a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | sub a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | mul a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | div a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | pow a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | mod a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | idx n i ih =>
      intro env1 env2 h
      have hi : ∀ s, (i.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simpa [FormalRV.Symbolic.NExpr.freeVars] using hs)
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih env1 env2 hi]
  | tableMax n i ih =>
      intro env1 env2 h
      have hi : ∀ s, (i.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simpa [FormalRV.Symbolic.NExpr.freeVars] using hs)
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih env1 env2 hi]
  | ifLt x y a b ihx ihy iha ihb =>
      intro env1 env2 h
      have hx : ∀ s, (x.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hy : ∀ s, (y.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs
        exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (Or.inl (by simpa using hs)))
      have ha : ∀ s, (a.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs
        exact h s (by
          simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (Or.inr (Or.inl (by simpa using hs))))
      have hb : ∀ s, (b.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs
        exact h s (by
          simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (Or.inr (Or.inr (by simpa using hs))))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihx env1 env2 hx, ihy env1 env2 hy, iha env1 env2 ha, ihb env1 env2 hb]
  -- ★ A RECORD BAND (`GExpr.recBand`, `00_GRAMMAR.md` §7) reads three index expressions, and its
  --   register contents come from the `ArrEnv`, which this lemma holds FIXED — so the three
  --   sub-expressions are the whole of what the variable environment can move.
  | recBand lo hi st ihlo ihhi ihst =>
      intro env1 env2 h
      have hlo : ∀ s, (lo.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hhi : ∀ s, (hi.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs
        exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (Or.inl (by simpa using hs)))
      have hst : ∀ s, (st.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs
        exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (Or.inr (by simpa using hs)))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihlo env1 env2 hlo, ihhi env1 env2 hhi, ihst env1 env2 hst]

/-- Folding two pointwise-EQUAL cost functions over the same list gives the same result.  (The
    `List.foldl_congr` in core kept fighting the accumulator; this is the shape the binder cases
    need.) -/
private theorem foldl_cost_congr (f g : Nat → Cost) (h : ∀ k, f k = g k) :
    ∀ (l : List Nat) (seed : Cost),
      l.foldl (fun acc k => acc + f k) seed = l.foldl (fun acc k => acc + g k) seed
  | [],      _    => rfl
  | k :: ks, seed => by
      simp only [List.foldl_cons, h k]
      exact foldl_cost_congr f g h ks (seed + g k)

/-! ## §2. `readsVarNP`, and the bracketing evaluator `evalB` -/

/-- **Does this cost expression read the loop index `v` OUTSIDE a predicate?**

    `CostExpr.readsVar` (`CostSym.lean:328`) answers the same question counting predicate positions
    as reads.  `evalB` never evaluates a predicate — an `iteE` becomes `comb` of both arms — so the
    predicate positions do not affect its value, and dropping them is what lets the `Cost.scale`
    collapse fire on the modular-arithmetic loops (whose bodies branch on `testBit`/`isZero` of a
    parameter but are otherwise index-uniform).  Everything else is `readsVar` verbatim. -/
def CostExpr.readsVarNP (v : String) : CostExpr → Bool
  | .lit _          => false
  | .add a b        => a.readsVarNP v || b.readsVarNP v
  | .rzAt k         => (k.freeVars []).contains v
  | .crzAt k        => (k.freeVars []).contains v
  | .iteE _ a b     => a.readsVarNP v || b.readsVarNP v
  | .sum w lo hi b  => (lo.freeVars []).contains v || (hi.freeVars []).contains v
                        || (w != v && b.readsVarNP v)
  | .sumDown w hi b => (hi.freeVars []).contains v || (w != v && b.readsVarNP v)

/-- **THE BRACKETING EVALUATOR.**  `CostExpr.eval` with the two environment-dependent decisions
    replaced by a parameter-free over- or under-approximation:

    * `iteE p a b ↦ comb (eval a) (eval b)` — the predicate is NOT evaluated.  With
      `comb = Cost.max` this is a ceiling of both branches, with `Cost.min` a floor.
    * `sum`/`sumDown` whose body does not read the binder (per `readsVarNP`) collapses to
      `Cost.scale n (body evaluated once)` instead of folding `n` times.  This is an EQUALITY, not
      an approximation — `evalB_congr_NP` is the proof — and it is what makes RSA-scale parameters
      evaluable at all.

    `rzAt`/`crzAt` are NOT widened: their index is an ordinary `GExpr` and evaluates exactly. -/
def CostExpr.evalB (comb : Cost → Cost → Cost) (env : VarEnv) (aenv : ArrEnv) : CostExpr → Cost
  | .lit c        => c
  | .add a b      => a.evalB comb env aenv + b.evalB comb env aenv
  | .rzAt k       => rzCost (k.eval env aenv)
  | .crzAt k      => crzCost (k.eval env aenv)
  | .iteE _ a b   => comb (a.evalB comb env aenv) (b.evalB comb env aenv)
  | .sum v lo hi b =>
      if b.readsVarNP v then
        (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => acc + b.evalB comb ((v, lo.eval env aenv + k) :: env) aenv) {}
      else
        Cost.scale (hi.eval env aenv - lo.eval env aenv)
          (b.evalB comb ((v, lo.eval env aenv) :: env) aenv)
  | .sumDown v hi b =>
      if b.readsVarNP v then
        ((List.range (hi.eval env aenv)).reverse).foldl
          (fun acc k => acc + b.evalB comb ((v, k) :: env) aenv) {}
      else
        Cost.scale (hi.eval env aenv) (b.evalB comb ((v, 0) :: env) aenv)

/-- **THE CEILING.**  Every `iteE` widened to the per-field maximum of both arms. -/
def CostExpr.evalCeil (env : VarEnv) (aenv : ArrEnv) (e : CostExpr) : Cost :=
  e.evalB Cost.max env aenv

/-- **THE FLOOR.**  Every `iteE` narrowed to the per-field minimum of both arms.  Unconditional:
    it assumes nothing about the parameters, and is correspondingly weak — the refined floor
    (`SystemBounds/FloorR.lean`, which decides the `isZero` arms under named coprimality
    hypotheses) is the one the headline interval uses. -/
def CostExpr.evalFloor (env : VarEnv) (aenv : ArrEnv) (e : CostExpr) : Cost :=
  e.evalB Cost.min env aenv

/-! ## §3. Congruence, and the two bracket theorems -/

/-- **THE CONGRUENCE FOR `evalB`.**  Environments agreeing on every variable the expression reads
    OUTSIDE a predicate give `evalB` the same cost.

    ⚠ This MIRRORS the shape of `CostExpr.eval_congr` (`CostSymFast.lean:155`); it does not reuse
    it.  `eval_congr`'s hypothesis quantifies over `readsVar`, which includes predicate positions;
    `evalB` never evaluates a predicate, so it is invariant under a strictly larger class of
    environment changes — and that extra strength is exactly what the `Cost.scale` collapse in the
    `sum` case needs (the body is invariant under the binder it does not read). -/
theorem evalB_congr_NP (comb : Cost → Cost → Cost) (aenv : ArrEnv) :
    ∀ (ce : CostExpr) (env1 env2 : VarEnv),
      (∀ s, ce.readsVarNP s = true → envLook env1 s = envLook env2 s) →
      ce.evalB comb env1 aenv = ce.evalB comb env2 aenv := by
  intro ce
  induction ce with
  | lit c => intro _ _ _; rfl
  | add a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, a.readsVarNP s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or, Bool.or_true])
      have hb : ∀ s, b.readsVarNP s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or, Bool.or_true])
      simp [CostExpr.evalB, iha env1 env2 ha, ihb env1 env2 hb]
  | rzAt k =>
      intro env1 env2 h
      have hk : ∀ s, (k.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simpa [CostExpr.readsVarNP] using hs)
      simp [CostExpr.evalB, GExpr.eval_congr_free aenv k env1 env2 hk]
  | crzAt k =>
      intro env1 env2 h
      have hk : ∀ s, (k.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simpa [CostExpr.readsVarNP] using hs)
      simp [CostExpr.evalB, GExpr.eval_congr_free aenv k env1 env2 hk]
  | iteE p a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, a.readsVarNP s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or, Bool.or_true])
      have hb : ∀ s, b.readsVarNP s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or, Bool.or_true])
      simp only [CostExpr.evalB, iha env1 env2 ha, ihb env1 env2 hb]
  | sum w lo hi b ih =>
      intro env1 env2 h
      have hlo : ∀ s, (lo.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or, Bool.or_true])
      have hhi : ∀ s, (hi.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or, Bool.or_true])
      have hlo' := GExpr.eval_congr_free aenv lo env1 env2 hlo
      have hhi' := GExpr.eval_congr_free aenv hi env1 env2 hhi
      -- Under the binder, `w` matches on both sides and everything else falls through to `h`.
      have hunder : ∀ (x : Nat), b.evalB comb ((w, x) :: env1) aenv
          = b.evalB comb ((w, x) :: env2) aenv := by
        intro x
        refine ih _ _ ?_
        intro s hs
        by_cases hws : w = s
        · subst hws; simp [envLook_cons_self]
        · rw [envLook_cons_ne _ _ hws, envLook_cons_ne _ _ hws]
          exact h s (by
            simp only [CostExpr.readsVarNP]
            have : (w != s) = true := by simp [bne_iff_ne, hws]
            simp only [this, hs, Bool.and_self, Bool.or_true])
      simp only [CostExpr.evalB, hlo', hhi']
      by_cases hread : b.readsVarNP w = true
      · simp only [if_pos hread]
        exact foldl_cost_congr _ _ (fun k => hunder _) _ _
      · simp only [if_neg hread]
        rw [hunder]
  | sumDown w hi b ih =>
      intro env1 env2 h
      have hhi : ∀ s, (hi.freeVars []).contains s = true → envLook env1 s = envLook env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVarNP, hs, Bool.true_or, Bool.or_true])
      have hhi' := GExpr.eval_congr_free aenv hi env1 env2 hhi
      have hunder : ∀ (x : Nat), b.evalB comb ((w, x) :: env1) aenv
          = b.evalB comb ((w, x) :: env2) aenv := by
        intro x
        refine ih _ _ ?_
        intro s hs
        by_cases hws : w = s
        · subst hws; simp [envLook_cons_self]
        · rw [envLook_cons_ne _ _ hws, envLook_cons_ne _ _ hws]
          exact h s (by
            simp only [CostExpr.readsVarNP]
            have : (w != s) = true := by simp [bne_iff_ne, hws]
            simp only [this, hs, Bool.and_self, Bool.or_true])
      simp only [CostExpr.evalB, hhi']
      by_cases hread : b.readsVarNP w = true
      · simp only [if_pos hread]
        exact foldl_cost_congr _ _ (fun k => hunder _) _ _
      · simp only [if_neg hread]
        rw [hunder]

/-- Congruence for the CEILING — an instance of `evalB_congr_NP`.  This is the theorem that lets a
    papers'-point pin discard `N`, `a`, `ainv` from the environment: those three occur in
    `50_Shor.prog`'s cost expression only inside `iteE` predicates, which `readsVarNP` does not
    count and `evalCeil` does not read. -/
theorem evalCeil_congr (aenv : ArrEnv) (ce : CostExpr) (env1 env2 : VarEnv)
    (h : ∀ s, ce.readsVarNP s = true → envLook env1 s = envLook env2 s) :
    ce.evalCeil env1 aenv = ce.evalCeil env2 aenv :=
  evalB_congr_NP Cost.max aenv ce env1 env2 h

/-- Congruence for the FLOOR — the same instance with `Cost.min`. -/
theorem evalFloor_congr (aenv : ArrEnv) (ce : CostExpr) (env1 env2 : VarEnv)
    (h : ∀ s, ce.readsVarNP s = true → envLook env1 s = envLook env2 s) :
    ce.evalFloor env1 aenv = ce.evalFloor env2 aenv :=
  evalB_congr_NP Cost.min aenv ce env1 env2 h

/-- **THE UPPER BRACKET, ABSTRACTLY.**  If `comb` dominates both its arguments then `evalB comb`
    dominates `eval` — at EVERY environment, for EVERY expression.  The two interesting cases are
    `iteE` (whichever branch the predicate selects, `comb` is above it) and the index-free `sum`
    (the fold's summands are all equal to the once-evaluated body, by `evalB_congr_NP`). -/
theorem eval_le_evalB_of_dominating (comb : Cost → Cost → Cost)
    (hleft : ∀ a b, Cost.le a (comb a b)) (hright : ∀ a b, Cost.le b (comb a b)) :
    ∀ (e : CostExpr) (env : VarEnv) (aenv : ArrEnv),
      Cost.le (e.eval env aenv) (e.evalB comb env aenv) := by
  intro e
  induction e with
  | lit c => intro _ _; exact Cost.le_refl _
  | add a b iha ihb =>
      intro env aenv
      simp only [CostExpr.eval, CostExpr.evalB]
      exact Cost.add_le_add (iha env aenv) (ihb env aenv)
  | rzAt k => intro _ _; exact Cost.le_refl _
  | crzAt k => intro _ _; exact Cost.le_refl _
  | iteE p a b iha ihb =>
      intro env aenv
      simp only [CostExpr.eval, CostExpr.evalB]
      by_cases hp : p.eval env aenv = true
      · simp only [hp, reduceIte]
        exact Cost.le_trans (iha env aenv) (hleft _ _)
      · simp only [Bool.not_eq_true] at hp
        simp only [hp, reduceIte]
        exact Cost.le_trans (ihb env aenv) (hright _ _)
  | sum v lo hi b ih =>
      intro env aenv
      simp only [CostExpr.eval, CostExpr.evalB]
      by_cases hread : b.readsVarNP v = true
      · simp only [if_pos hread]
        exact foldl_add_le _ _ (fun k => ih _ _) _ _ _ (Cost.le_refl _)
      · simp only [if_neg hread]
        have hpoint : ∀ k : Nat,
            Cost.le (b.eval ((v, lo.eval env aenv + k) :: env) aenv)
                    (b.evalB comb ((v, lo.eval env aenv) :: env) aenv) := by
          intro k
          refine Cost.le_trans (ih _ _) ?_
          refine Cost.le_of_eq (evalB_congr_NP comb aenv b _ _ ?_)
          intro s hs
          by_cases hvs : v = s
          · subst hvs; exact absurd hs hread
          · rw [envLook_cons_ne _ _ hvs, envLook_cons_ne _ _ hvs]
        have := foldl_add_le_scale _ _ hpoint
          (List.range (hi.eval env aenv - lo.eval env aenv)) ({} : Cost)
        simpa [cost_empty_add] using this
  | sumDown v hi b ih =>
      intro env aenv
      simp only [CostExpr.eval, CostExpr.evalB]
      by_cases hread : b.readsVarNP v = true
      · simp only [if_pos hread]
        exact foldl_add_le _ _ (fun k => ih _ _) _ _ _ (Cost.le_refl _)
      · simp only [if_neg hread]
        have hpoint : ∀ k : Nat,
            Cost.le (b.eval ((v, k) :: env) aenv)
                    (b.evalB comb ((v, 0) :: env) aenv) := by
          intro k
          refine Cost.le_trans (ih _ _) ?_
          refine Cost.le_of_eq (evalB_congr_NP comb aenv b _ _ ?_)
          intro s hs
          by_cases hvs : v = s
          · subst hvs; exact absurd hs hread
          · rw [envLook_cons_ne _ _ hvs, envLook_cons_ne _ _ hvs]
        have := foldl_add_le_scale _ _ hpoint
          ((List.range (hi.eval env aenv)).reverse) ({} : Cost)
        simpa [cost_empty_add] using this

/-- **THE LOWER BRACKET, ABSTRACTLY** — the exact dual. -/
theorem evalB_le_eval_of_dominated (comb : Cost → Cost → Cost)
    (hleft : ∀ a b, Cost.le (comb a b) a) (hright : ∀ a b, Cost.le (comb a b) b) :
    ∀ (e : CostExpr) (env : VarEnv) (aenv : ArrEnv),
      Cost.le (e.evalB comb env aenv) (e.eval env aenv) := by
  intro e
  induction e with
  | lit c => intro _ _; exact Cost.le_refl _
  | add a b iha ihb =>
      intro env aenv
      simp only [CostExpr.eval, CostExpr.evalB]
      exact Cost.add_le_add (iha env aenv) (ihb env aenv)
  | rzAt k => intro _ _; exact Cost.le_refl _
  | crzAt k => intro _ _; exact Cost.le_refl _
  | iteE p a b iha ihb =>
      intro env aenv
      simp only [CostExpr.eval, CostExpr.evalB]
      by_cases hp : p.eval env aenv = true
      · simp only [hp, reduceIte]
        exact Cost.le_trans (hleft _ _) (iha env aenv)
      · simp only [Bool.not_eq_true] at hp
        simp only [hp, reduceIte]
        exact Cost.le_trans (hright _ _) (ihb env aenv)
  | sum v lo hi b ih =>
      intro env aenv
      simp only [CostExpr.eval, CostExpr.evalB]
      by_cases hread : b.readsVarNP v = true
      · simp only [if_pos hread]
        exact foldl_add_le _ _ (fun k => ih _ _) _ _ _ (Cost.le_refl _)
      · simp only [if_neg hread]
        have hpoint : ∀ k : Nat,
            Cost.le (b.evalB comb ((v, lo.eval env aenv) :: env) aenv)
                    (b.eval ((v, lo.eval env aenv + k) :: env) aenv) := by
          intro k
          refine Cost.le_trans ?_ (ih _ _)
          refine Cost.le_of_eq (evalB_congr_NP comb aenv b _ _ ?_)
          intro s hs
          by_cases hvs : v = s
          · subst hvs; exact absurd hs hread
          · rw [envLook_cons_ne _ _ hvs, envLook_cons_ne _ _ hvs]
        have := scale_le_foldl_add _ _ hpoint
          (List.range (hi.eval env aenv - lo.eval env aenv)) ({} : Cost)
        simpa [cost_empty_add] using this
  | sumDown v hi b ih =>
      intro env aenv
      simp only [CostExpr.eval, CostExpr.evalB]
      by_cases hread : b.readsVarNP v = true
      · simp only [if_pos hread]
        exact foldl_add_le _ _ (fun k => ih _ _) _ _ _ (Cost.le_refl _)
      · simp only [if_neg hread]
        have hpoint : ∀ k : Nat,
            Cost.le (b.evalB comb ((v, 0) :: env) aenv)
                    (b.eval ((v, k) :: env) aenv) := by
          intro k
          refine Cost.le_trans ?_ (ih _ _)
          refine Cost.le_of_eq (evalB_congr_NP comb aenv b _ _ ?_)
          intro s hs
          by_cases hvs : v = s
          · subst hvs; exact absurd hs hread
          · rw [envLook_cons_ne _ _ hvs, envLook_cons_ne _ _ hvs]
        have := scale_le_foldl_add _ _ hpoint
          ((List.range (hi.eval env aenv)).reverse) ({} : Cost)
        simpa [cost_empty_add] using this

/-- **★ THE CEILING IS AN UPPER BOUND — ∀ expression, ∀ environment.** -/
theorem eval_le_evalCeil (e : CostExpr) (env : VarEnv) (aenv : ArrEnv) :
    Cost.le (e.eval env aenv) (e.evalCeil env aenv) :=
  eval_le_evalB_of_dominating Cost.max Cost.le_max_left Cost.le_max_right e env aenv

#verify_clean FormalRV.Shor.Program.GateLang.eval_le_evalCeil

/-- **★ THE FLOOR IS A LOWER BOUND — ∀ expression, ∀ environment.** -/
theorem evalFloor_le_eval (e : CostExpr) (env : VarEnv) (aenv : ArrEnv) :
    Cost.le (e.evalFloor env aenv) (e.eval env aenv) :=
  evalB_le_eval_of_dominated Cost.min Cost.min_le_left Cost.min_le_right e env aenv

#verify_clean FormalRV.Shor.Program.GateLang.evalFloor_le_eval

#verify_clean FormalRV.Shor.Program.GateLang.evalCeil_congr
#verify_clean FormalRV.Shor.Program.GateLang.evalFloor_congr
#verify_clean FormalRV.Shor.Program.GateLang.evalB_congr_NP
#verify_clean FormalRV.Shor.Program.GateLang.foldl_add_le

end FormalRV.Shor.Program.GateLang

/-! ## §4. ANTI-VACUITY CONTROLS — kernel-checked, not `#eval`

`#verify_clean` cannot see vacuity.  Three ways the section above could be green and empty, each
refuted by a `decide` on a concrete expression:

1. `Cost.le` could be `True` in disguise — refuted by `cost_le_refuses`;
2. `evalCeil` could agree with `eval` (no widening at `iteE` at all) — refuted by
   `bracketProbe_ceil_gt_eval`, where the predicate is FALSE (`isZero (lit 1)`), `eval` takes the
   `3` arm and `evalCeil` still reports `10`;
3. the bracket could be degenerate (floor = ceiling) — refuted by `bracketProbe_floor_lt_ceil`.

The corresponding control ON THE PARSED ARTIFACT is stated in `scratchpad/verify/T2_guard.lean`
(`shCE.evalCeil witnessPt.env [] ≠ shCE.eval witnessPt.env []`, 36546 ≠ 35370): it cannot live
here, because `SystemBounds/Parse.lean` imports THIS module and the reverse import would be a
cycle. -/

namespace FormalRV.Audit.Vanilla.SystemBounds

open FormalRV.Shor.Program.GateLang

/-! The §0-§3 names are declared in the namespace of the types they extend
    (`FormalRV.Shor.Program.GateLang`, where `Cost` and `CostExpr` live), as the house rule asks.
    They are re-exported here so a downstream `SystemBounds` file can reach them under either
qualification without opening two namespaces. -/
export FormalRV.Shor.Program.GateLang
  (foldl_add_le foldl_add_le_scale scale_le_foldl_add envLook
   eval_le_evalCeil evalFloor_le_eval evalB_congr_NP evalCeil_congr evalFloor_congr
   eval_le_evalB_of_dominating evalB_le_eval_of_dominated)

/-- A two-armed branch whose predicate is FALSE (`1` is not zero): `eval` takes the `else` arm
    (`t = 3`), the ceiling reports `t = 10` and the floor `t = 3`. -/
def bracketProbe : CostExpr :=
  .iteE (.isZero (.lit 1)) (.lit { t := 10 }) (.lit { t := 3 })

theorem bracketProbe_eval : (bracketProbe.eval [] []).t = 3 := by decide

/-- [CTRL] The ceiling STRICTLY exceeds the value — the `iteE` really is widened. -/
theorem bracketProbe_ceil_gt_eval :
    (bracketProbe.eval [] []).t < (bracketProbe.evalCeil [] []).t := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.bracketProbe_ceil_gt_eval

/-- [CTRL] The bracket has a non-empty interior: floor < ceiling. -/
theorem bracketProbe_floor_lt_ceil :
    (bracketProbe.evalFloor [] []).t < (bracketProbe.evalCeil [] []).t := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.bracketProbe_floor_lt_ceil

/-- [CTRL] …and the bracket theorems are instantiable at that probe, so they are not vacuous. -/
theorem bracketProbe_sandwich :
    Cost.le (bracketProbe.evalFloor [] []) (bracketProbe.eval [] []) ∧
    Cost.le (bracketProbe.eval [] []) (bracketProbe.evalCeil [] []) :=
  ⟨evalFloor_le_eval bracketProbe [] [], eval_le_evalCeil bracketProbe [] []⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.bracketProbe_sandwich

/-- [CTRL] `Cost.le` is NOT `True`: it refuses a pair that violates a single field. -/
theorem cost_le_refuses : ¬ Cost.le { t := 5 } { t := 3 } := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.cost_le_refuses

/-- The `Cost.scale` collapse is an EQUALITY where it fires, not a widening: a loop whose body is
    a literal is priced identically by `eval` and by both bracket evaluators. -/
def scaleProbe : CostExpr := .sum "i" (.lit 0) (.lit 7) (.lit { t := 2 })

theorem scaleProbe_collapse_exact :
    scaleProbe.eval [] [] = scaleProbe.evalCeil [] [] ∧
    scaleProbe.eval [] [] = scaleProbe.evalFloor [] [] := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.scaleProbe_collapse_exact

/-! ### COMPUTED, NOT VERIFIED -/

#guard (bracketProbe.evalCeil [] []).t == 10
#guard (bracketProbe.eval [] []).t == 3
#guard (bracketProbe.evalFloor [] []).t == 3
#guard (scaleProbe.eval [] []).t == 14

end FormalRV.Audit.Vanilla.SystemBounds
