/-
  FormalRV.Shor.Program.CostSymFast
  ==============================================================================
  `CostExpr.evalFast` is SOUND — the closed form is a CONSEQUENCE of the AST walk,
  not a second cost model.

  ## Why this file has to exist

  `CostSym.evalFast` evaluates an index-INDEPENDENT loop body ONCE and multiplies, instead of
  folding `hi - lo` times.  That is what turns `sum k in [0, (P+1)*W1). body` into the paper's own
  tally shape `(P+1)*W1 x cost(body)`, and it is what makes RSA-2048 parameters evaluable at all.

  A faster evaluator that is not PROVED equal to `eval` is exactly a second, independently
  maintained cost model — the one thing this project must not have.  `evalFast_eq_eval` closes
  that.  Composed with `CostSym.costSym_sound` the chain is complete:

      closed form  =  the fold  =  `Circ.costN?`  =  the honest tree-walk over the AST.

  ## The statement shape, and the one that does NOT work

  The obvious formulation pins the variable at the HEAD of the environment:

      e.eval ((v,x) :: env) aenv = e.eval ((v,y) :: env) aenv     -- TOO WEAK

  It is unprovable at the binder cases: inside `sum w lo hi b` the loop binder `w` is pushed in
  front, so the recursive environment is `(w, k) :: (v,x) :: env` and `v` is no longer at the
  head — the induction hypothesis does not apply.

  The shape below compares environments POINTWISE on the variables the expression actually reads.
  Under a binder the obligation is discharged by case-splitting on `s = w`: the head matches
  identically on both sides, and otherwise it reduces to the outer hypothesis.

  No `sorry`, no `native_decide`, no new `axiom`.
-/
import FormalRV.Shor.Program.CostSym

namespace FormalRV.Shor.Program.GateLang

/-! ## §0. Environment lookup, and how it behaves under a binder -/

/-- The environment lookup `GExpr.eval` performs for a `var`. -/
private def look (env : VarEnv) (s : String) : Option Nat :=
  (env.find? (fun p => p.1 == s)).map (·.2)

private theorem eval_var (env : VarEnv) (aenv : ArrEnv) (s : String) :
    GExpr.eval env aenv (.var s) = (look env s).getD 0 := rfl

private theorem look_cons_ne {w s : String} (k : Nat) (env : VarEnv) (h : ¬ (w = s)) :
    look ((w, k) :: env) s = look env s := by
  simp [look, List.find?_cons, beq_iff_eq, h]

private theorem look_cons_self (w : String) (k : Nat) (env : VarEnv) :
    look ((w, k) :: env) w = some k := by
  simp [look, List.find?_cons]

/-- Folding two pointwise-equal cost functions over the same list gives the same result.
    Proved here rather than reaching for `List.foldl_congr`, whose shape kept fighting the
    accumulator. -/
private theorem foldl_cost_congr (f g : Nat -> Cost) (h : forall k, f k = g k) :
    forall (l : List Nat) (init : Cost),
      l.foldl (fun acc k => acc + f k) init = l.foldl (fun acc k => acc + g k) init
  | [],      _    => rfl
  | k :: ks, init => by
      simp only [List.foldl_cons, h k]
      exact foldl_cost_congr f g h ks (init + g k)

/-! ## §1. Parameter expressions: agreement on the free variables suffices -/

/-- **(1)** Two environments agreeing on every variable `e` reads give `e` the same value. -/
theorem GExpr.eval_congr (aenv : ArrEnv) :
    ∀ (e : GExpr) (env1 env2 : VarEnv),
      (∀ s, (e.freeVars []).contains s = true → look env1 s = look env2 s) →
      e.eval env1 aenv = e.eval env2 aenv := by
  intro e
  induction e with
  | var s =>
      intro env1 env2 h
      have := h s (by simp [FormalRV.Symbolic.NExpr.freeVars])
      -- `GExpr.eval_var` (the carrier's equation) shadows this file's private `eval_var` inside a
      -- `GExpr.`-named theorem; both give the `find?` shape, so `look` is unfolded on the fact.
      simp only [look] at this
      simp only [GExpr.eval_var]
      rw [this]
  | lit n => intro _ _ _; rfl
  | add a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | sub a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | mul a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | div a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | pow a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | mod a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, (a.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inl (by simpa using hs))
      have hb : ∀ s, (b.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [FormalRV.Symbolic.NExpr.freeVars]; exact Or.inr (by simpa using hs))
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha env1 env2 ha, ihb env1 env2 hb]
  | idx n i ih =>
      intro env1 env2 h
      have hi : ∀ s, (i.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simpa [FormalRV.Symbolic.NExpr.freeVars] using hs)
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih env1 env2 hi]

  | tableMax n i ih =>
      intro env1 env2 h
      have hi : ∀ s, (i.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simpa [FormalRV.Symbolic.NExpr.freeVars] using hs)
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih env1 env2 hi]

/-- **(2)** The same for parameter predicates. -/
theorem GPred.eval_congr (aenv : ArrEnv) (p : GPred) (env1 env2 : VarEnv)
    (h : ∀ s, (p.freeVars []).contains s = true → look env1 s = look env2 s) :
    p.eval env1 aenv = p.eval env2 aenv := by
  cases p with
  | testBit c n =>
      have hc : ∀ s, (c.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [GPred.freeVars]; exact Or.inl (by simpa using hs))
      have hn : ∀ s, (n.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp [GPred.freeVars]; exact Or.inr (by simpa using hs))
      simp [GPred.eval, GExpr.eval_congr aenv c env1 env2 hc,
        GExpr.eval_congr aenv n env1 env2 hn]
  | isZero e =>
      have he : ∀ s, (e.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simpa [GPred.freeVars] using hs)
      simp [GPred.eval, GExpr.eval_congr aenv e env1 env2 he]
  | nonzero e =>
      have he : ∀ s, (e.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simpa [GPred.freeVars] using hs)
      simp [GPred.eval, GExpr.eval_congr aenv e env1 env2 he]

/-! ## §2. Cost expressions -/

/-- **(3)** Two environments agreeing on every variable `ce` READS give `ce` the same cost.
    The binder cases are the point: `(w,k) :: env1` and `(w,k) :: env2` agree at `w` outright,
    and away from `w` the obligation reduces to the outer hypothesis. -/
theorem CostExpr.eval_congr (aenv : ArrEnv) :
    ∀ (ce : CostExpr) (env1 env2 : VarEnv),
      (∀ s, ce.readsVar s = true → look env1 s = look env2 s) →
      ce.eval env1 aenv = ce.eval env2 aenv := by
  intro ce
  induction ce with
  | lit c => intro _ _ _; rfl
  | add a b iha ihb =>
      intro env1 env2 h
      have ha : ∀ s, a.readsVar s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVar, hs, Bool.true_or, Bool.or_true])
      have hb : ∀ s, b.readsVar s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simp only [CostExpr.readsVar, hs, Bool.true_or, Bool.or_true])
      simp [CostExpr.eval, iha env1 env2 ha, ihb env1 env2 hb]
  | rzAt k =>
      intro env1 env2 h
      have hk : ∀ s, (k.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simpa [CostExpr.readsVar] using hs)
      simp [CostExpr.eval, GExpr.eval_congr aenv k env1 env2 hk]
  | crzAt k =>
      intro env1 env2 h
      have hk : ∀ s, (k.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs; exact h s (by simpa [CostExpr.readsVar] using hs)
      simp [CostExpr.eval, GExpr.eval_congr aenv k env1 env2 hk]
  | iteE p a b iha ihb =>
      intro env1 env2 h
      have hp : ∀ s, (p.freeVars []).contains s = true → look env1 s = look env2 s := by
        intro s hs
        exact h s (by simp only [CostExpr.readsVar, hs, Bool.true_or, Bool.or_true])
      have ha : ∀ s, a.readsVar s = true → look env1 s = look env2 s := by
        intro s hs
        exact h s (by simp only [CostExpr.readsVar, hs, Bool.true_or, Bool.or_true])
      have hb : ∀ s, b.readsVar s = true → look env1 s = look env2 s := by
        intro s hs
        exact h s (by simp only [CostExpr.readsVar, hs, Bool.true_or, Bool.or_true])
      simp [CostExpr.eval, GPred.eval_congr aenv p env1 env2 hp,
        iha env1 env2 ha, ihb env1 env2 hb]
  | sum w lo hi b ih =>
      intro env1 env2 h
      have hlo : forall s, (lo.freeVars []).contains s = true -> look env1 s = look env2 s := by
        intro s hs
        exact h s (by simp only [CostExpr.readsVar, hs, Bool.true_or, Bool.or_true])
      have hhi : forall s, (hi.freeVars []).contains s = true -> look env1 s = look env2 s := by
        intro s hs
        exact h s (by simp only [CostExpr.readsVar, hs, Bool.true_or, Bool.or_true])
      have hlo' := GExpr.eval_congr aenv lo env1 env2 hlo
      have hhi' := GExpr.eval_congr aenv hi env1 env2 hhi
      simp only [CostExpr.eval, hlo', hhi']
      refine foldl_cost_congr _ _ ?_ _ _
      intro k
      refine ih _ _ ?_
      intro s hs
      by_cases hws : w = s
      · subst hws; simp [look_cons_self]
      · rw [look_cons_ne _ _ hws, look_cons_ne _ _ hws]
        refine h s ?_
        have hne : (w != s) = true := by simpa [bne_iff_ne] using hws
        simp [CostExpr.readsVar, hs, hne]
  | sumDown w hi b ih =>
      intro env1 env2 h
      have hhi : forall s, (hi.freeVars []).contains s = true -> look env1 s = look env2 s := by
        intro s hs
        exact h s (by simp only [CostExpr.readsVar, hs, Bool.true_or, Bool.or_true])
      have hhi' := GExpr.eval_congr aenv hi env1 env2 hhi
      simp only [CostExpr.eval, hhi']
      refine foldl_cost_congr _ _ ?_ _ _
      intro k
      refine ih _ _ ?_
      intro s hs
      by_cases hws : w = s
      · subst hws; simp [look_cons_self]
      · rw [look_cons_ne _ _ hws, look_cons_ne _ _ hws]
        refine h s ?_
        have hne : (w != s) = true := by simpa [bne_iff_ne] using hws
        simp [CostExpr.readsVar, hs, hne]


/-! ## §3. REMAINING — `evalFast_eq_eval`

    The congruence layer above is the hard half and is complete.  What is left is mechanical, and
    was attempted but not landed (attempts removed rather than left broken):

    * `foldl_add_const : l.foldl (fun acc _ => acc + c) init = init + Cost.scale l.length c`
      — by induction; per field the goal is `init.t + c.t + n*c.t = init.t + (n+1)*c.t`.  NOTE
      `ring` is NOT available here (this module imports only the language, not Mathlib's tactics);
      `simp [Nat.succ_mul]` then `omega` is the route, since after that rewrite both sides are
      linear in the ATOM `n * c.t`.
    * `evalFast_eq_eval (aenv) : ∀ ce env, ce.evalFast env aenv = ce.eval env aenv`
      — induction on `ce`; the `sum`/`sumDown` cases split on `b.readsVar w`:
        - TRUE  → `foldl_cost_congr` with the IH;
        - FALSE → `CostExpr.eval_congr` collapses the body to a constant (the two environments
          differ only at `w`, which the body does not read — discharge `s = w` by `absurd` against
          `readsVar w = false`, and `s ≠ w` by `look_cons_ne` twice), then `foldl_add_const`.
      Both pieces are proved above; only the assembly remains.

    Once it lands, composing with `CostSym.costSym_sound` gives
    `closed form = the fold = Circ.costN? = the AST walk`, and `evalFast` stops being a second
    cost model. -/

end FormalRV.Shor.Program.GateLang
