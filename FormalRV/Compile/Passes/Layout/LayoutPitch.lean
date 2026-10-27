import FormalRV.Compile.Passes.Layout.LayoutConv

/-!
# The pitch of a loop whose trip width varies with its binder

A loop `for v ∈ [lo, hi)` lays trip `v` at `start + (v - lo)·W` and advances the cursors by
`(hi - lo)·W`.  The loop rules ask only that no trip is wider than `W` (`Cursors.Within`).  When
a trip's width `w` mentions `v`, R1 takes for `W` an upper bound of `w` over the range, found by
a polarity walk (`Gexpr.extremes`, `Gexpr.bound_over`):

* `+` and `·` take low from low and high from high;
* monus and floor division take the high of the left operand against the low of the right, and
  a quotient is bounded by its dividend unless the divisor's low bound is a positive literal;
* `x ^ e` follows `x` when `e` does not mention the binder, and `e` when `x` is a literal `≥ 1`;
* a remainder is at most its dividend, or one less than a divisor that does not mention the
  binder;
* a table read at the binder is at most the table's maximum below the read's bound.

`extremes` mirrors that walk, including where it is loose, so that the loop's printed bands
convert to R1's.  `extremes_sound` proves that the pair brackets the expression at every binder
value in the range; the loop rules use only the upper half (`boundCursors_sound`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open FormalRV.Symbolic (NExpr ScalarEnv ArrEnv tableOf tableMaximum)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Conv (ce ce_eval)
open FormalRV.Compile.Passes.QecSemantics (Env)

/-- The expression reads the binder `v` (`Gexpr.mentions`). -/
def mentions (v : String) (x : IdxExpr) : Bool := (x.freeVars []).contains v

/-- `[x < y]` over ℕ, spelled as R1 spells it (`Gexpr.lt_i`). -/
def ltE (x y : IdxExpr) : IdxExpr := .sub (.lit 1) (.sub (.lit 1) (.sub y x))

/-- `1 − b`: the negation of a 0/1 bracket (`Gexpr.not_i`). -/
def notE (b : IdxExpr) : IdxExpr := .sub (.lit 1) b

/-- `[x = y]` over ℕ (`Gexpr.eq_i`). -/
def eqBracket (x y : IdxExpr) : IdxExpr := .mul (notE (ltE x y)) (notE (ltE y x))

/-- A quotient's high bound: the dividend's, divided by the divisor's low bound when that
bound is a positive literal. -/
def divHigh (ha lb : IdxExpr) : IdxExpr :=
  match ce lb with
  | .lit k => if 0 < k then .div ha (.lit k) else ha
  | _ => ha

/-- A remainder's high bound by a divisor `b` that does not mention the binder: the dividend's
when `b = 0` (`a % 0 = a`), else `b - 1`. -/
def modHigh (b ha : IdxExpr) : IdxExpr :=
  .add (.mul (eqBracket b (.lit 0)) ha) (.mul (ltE (.lit 0) b) (.sub b (.lit 1)))

/-- Combine two sub-results. -/
def both {α : Type} (f : α → α → α) : Option α → Option α → Option α
  | some p, some q => some (f p q)
  | _, _ => none

/-- **The polarity walk** (`Gexpr.extremes`): `some (l, h)` with `l ≤ x ≤ h` at every value of
`v` in `[lo, hi)`; `none` where no endpoint is known to bound `x`. -/
def extremes (v : String) (lo hi : IdxExpr) : IdxExpr → Option (IdxExpr × IdxExpr)
  | .lit n => some (.lit n, .lit n)
  | .var u => if u = v then some (lo, ce (.sub hi (.lit 1))) else some (.var u, .var u)
  | .add a b =>
      both (fun p q ↦ (.add p.1 q.1, .add p.2 q.2)) (extremes v lo hi a) (extremes v lo hi b)
  | .mul a b =>
      both (fun p q ↦ (.mul p.1 q.1, .mul p.2 q.2)) (extremes v lo hi a) (extremes v lo hi b)
  | .sub a b =>
      both (fun p q ↦ (.sub p.1 q.2, .sub p.2 q.1)) (extremes v lo hi a) (extremes v lo hi b)
  | .div a b =>
      both (fun p q ↦ (.lit 0, divHigh p.2 q.1)) (extremes v lo hi a) (extremes v lo hi b)
  | .pow a b =>
      if !mentions v (.pow a b) then some (.pow a b, .pow a b)
      else if !mentions v b then (extremes v lo hi a).map fun p ↦ (.pow p.1 b, .pow p.2 b)
      else
        match a with
        | .lit k =>
            if 1 ≤ k then (extremes v lo hi b).map fun p ↦ (.pow (.lit k) p.1, .pow (.lit k) p.2)
            else none
        | _ => none
  | .mod a b =>
      if !mentions v (.mod a b) then some (.mod a b, .mod a b)
      else if !mentions v b then
        match ce b with
        | .lit k =>
            if 0 < k then some (.lit 0, .lit (k - 1))
            else (extremes v lo hi a).map fun p ↦ (.lit 0, modHigh b p.2)
        | _ => (extremes v lo hi a).map fun p ↦ (.lit 0, modHigh b p.2)
      else (extremes v lo hi a).map fun p ↦ (.lit 0, p.2)
  | .idx name i =>
      if mentions v i then
        (extremes v lo hi i).map fun p ↦ (.lit 0, .tableMax name (ce (.add p.2 (.lit 1))))
      else some (.idx name i, .idx name i)
  | .tableMax name bd =>
      if mentions v bd then (extremes v lo hi bd).map fun p ↦ (.lit 0, .tableMax name p.2)
      else some (.tableMax name bd, .tableMax name bd)
  | .ifLt x y a b =>
      if mentions v (.ifLt x y a b) then none else some (.ifLt x y a b, .ifLt x y a b)
  | .recBand l h s =>
      if mentions v (.recBand l h s) then none else some (.recBand l h s, .recBand l h s)

/-- A width's bound over the range (`Gexpr.bound_over`): the width itself when it does not
mention the binder. -/
def boundOver (v : String) (lo hi x : IdxExpr) : Option IdxExpr :=
  if !mentions v x then some x
  else if mentions v lo || mentions v hi then none
  else (extremes v lo hi x).map fun p ↦ ce p.2

/-- A loop pitch: every cursor's width bounded over the range. -/
def boundCursors (v : String) (lo hi : IdxExpr) (w : Cursors) : Option Cursors :=
  match boundOver v lo hi w.syn, boundOver v lo hi w.phys, boundOver v lo hi w.logical,
      boundOver v lo hi w.records with
  | some s, some p, some l, some r => some ⟨s, p, l, r⟩
  | _, _, _, _ => none

/-! ## Soundness -/

theorem both_some {α : Type} {f : α → α → α} {x y : Option α} {r : α}
    (h : both f x y = some r) : ∃ p q, x = some p ∧ y = some q ∧ r = f p q := by
  cases x <;> cases y <;> simp only [both, reduceCtorEq, Option.some.injEq] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

theorem le_tableMaximum (t : ℕ → ℕ) {i : ℕ} : ∀ {n : ℕ}, i < n → t i ≤ tableMaximum t n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      simp only [tableMaximum]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact le_max_of_le_left (le_tableMaximum t h)
      · exact le_max_right _ _

theorem tableMaximum_mono (t : ℕ → ℕ) {m : ℕ} : ∀ {n : ℕ}, m ≤ n → tableMaximum t m ≤ tableMaximum t n
  | 0, h => by rw [Nat.le_zero.mp h]
  | n + 1, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h | rfl
      · simp only [tableMaximum]
        exact le_max_of_le_left (tableMaximum_mono t (Nat.lt_succ_iff.mp h))
      · exact le_refl _

section
variable {E : Type} [ScalarEnv E] (σ : E) (aenv : ArrEnv)

theorem eval_ltE (x y : IdxExpr) :
    (ltE x y).eval σ aenv = if x.eval σ aenv < y.eval σ aenv then 1 else 0 := by
  simp only [ltE, NExpr.eval]
  split_ifs <;> omega

theorem eval_modHigh (b ha : IdxExpr) :
    (modHigh b ha).eval σ aenv = if b.eval σ aenv = 0 then ha.eval σ aenv else b.eval σ aenv - 1 := by
  simp only [modHigh, eqBracket, notE, NExpr.eval, eval_ltE]
  by_cases hb : b.eval σ aenv = 0
  · simp [hb]
  · have : 0 < b.eval σ aenv := Nat.pos_of_ne_zero hb
    simp [hb, this]

theorem eval_lit_of_ce {b : IdxExpr} {k : ℕ} (h : ce b = .lit k) : b.eval σ aenv = k := by
  rw [← ce_eval σ aenv b, h]; rfl

theorem eval_divHigh {a b ha lb : IdxExpr} (hA : a.eval σ aenv ≤ ha.eval σ aenv)
    (hB : lb.eval σ aenv ≤ b.eval σ aenv) :
    a.eval σ aenv / b.eval σ aenv ≤ (divHigh ha lb).eval σ aenv := by
  unfold divHigh
  split
  · rename_i k hk
    have hlb := eval_lit_of_ce σ aenv hk
    split_ifs with hpos
    · simp only [NExpr.eval]
      exact Nat.div_le_div hA (by omega) (by omega)
    · exact (Nat.div_le_self _ _).trans hA
  · exact (Nat.div_le_self _ _).trans hA

variable {σ aenv}

/-- **The walk is sound**: at a binder value in `[lo, hi)`, the pair brackets the expression. -/
theorem extremes_sound {v : String} {lo hi : IdxExpr} (hlo : lo.eval σ aenv ≤ ScalarEnv.get σ v)
    (hhi : ScalarEnv.get σ v < hi.eval σ aenv) :
    ∀ (x l h : IdxExpr), extremes v lo hi x = some (l, h) →
      l.eval σ aenv ≤ x.eval σ aenv ∧ x.eval σ aenv ≤ h.eval σ aenv := by
  intro x
  induction x with
  | lit n =>
      intro l h hx
      simp only [extremes, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨le_refl _, le_refl _⟩
  | var u =>
      intro l h hx
      simp only [extremes] at hx
      split_ifs at hx with huv
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        subst huv
        simp only [ce_eval, NExpr.eval]
        omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨le_refl _, le_refl _⟩
  | add a b iha ihb =>
      intro l h hx
      obtain ⟨⟨la, ha⟩, ⟨lb, hb⟩, hA, hB, hr⟩ := both_some hx
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨h1, h2⟩ := iha _ _ hA
      obtain ⟨h3, h4⟩ := ihb _ _ hB
      simp only [NExpr.eval]
      omega
  | mul a b iha ihb =>
      intro l h hx
      obtain ⟨⟨la, ha⟩, ⟨lb, hb⟩, hA, hB, hr⟩ := both_some hx
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨h1, h2⟩ := iha _ _ hA
      obtain ⟨h3, h4⟩ := ihb _ _ hB
      simp only [NExpr.eval]
      exact ⟨Nat.mul_le_mul h1 h3, Nat.mul_le_mul h2 h4⟩
  | sub a b iha ihb =>
      intro l h hx
      obtain ⟨⟨la, ha⟩, ⟨lb, hb⟩, hA, hB, hr⟩ := both_some hx
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨h1, h2⟩ := iha _ _ hA
      obtain ⟨h3, h4⟩ := ihb _ _ hB
      simp only [NExpr.eval]
      omega
  | div a b iha ihb =>
      intro l h hx
      obtain ⟨⟨la, ha⟩, ⟨lb, hb⟩, hA, hB, hr⟩ := both_some hx
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨_, h2⟩ := iha _ _ hA
      obtain ⟨h3, _⟩ := ihb _ _ hB
      exact ⟨Nat.zero_le _, eval_divHigh σ aenv h2 h3⟩
  | pow a b iha ihb =>
      intro l h hx
      simp only [extremes] at hx
      split_ifs at hx with hm hb
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨le_refl _, le_refl _⟩
      · obtain ⟨⟨la, ha⟩, hA, hr⟩ := Option.map_eq_some_iff.mp hx
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨h1, h2⟩ := iha _ _ hA
        simp only [NExpr.eval]
        exact ⟨Nat.pow_le_pow_left h1 _, Nat.pow_le_pow_left h2 _⟩
      · split at hx
        · rename_i k
          split_ifs at hx with hk
          obtain ⟨⟨lb, hb'⟩, hB, hr⟩ := Option.map_eq_some_iff.mp hx
          simp only [Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          obtain ⟨h1, h2⟩ := ihb _ _ hB
          simp only [NExpr.eval]
          exact ⟨Nat.pow_le_pow_right hk h1, Nat.pow_le_pow_right hk h2⟩
        · cases hx
  | mod a b iha _ =>
      intro l h hx
      simp only [extremes] at hx
      split_ifs at hx with hm hb
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨le_refl _, le_refl _⟩
      · split at hx
        · rename_i k hk
          have hbk := eval_lit_of_ce σ aenv hk
          split_ifs at hx with hpos
          · simp only [Option.some.injEq, Prod.mk.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            simp only [NExpr.eval]
            rw [hbk]
            exact ⟨Nat.zero_le _, Nat.le_sub_one_of_lt (Nat.mod_lt _ hpos)⟩
          · obtain ⟨⟨la, ha⟩, hA, hr⟩ := Option.map_eq_some_iff.mp hx
            simp only [Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            obtain ⟨_, h2⟩ := iha _ _ hA
            refine ⟨Nat.zero_le _, ?_⟩
            simp only [NExpr.eval, eval_modHigh]
            have hb0 : b.eval σ aenv = 0 := by omega
            simp only [hb0, if_true, Nat.mod_zero]
            exact h2
        · obtain ⟨⟨la, ha⟩, hA, hr⟩ := Option.map_eq_some_iff.mp hx
          simp only [Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          obtain ⟨_, h2⟩ := iha _ _ hA
          refine ⟨Nat.zero_le _, ?_⟩
          simp only [NExpr.eval, eval_modHigh]
          split_ifs with hb0
          · rw [hb0, Nat.mod_zero]; exact h2
          · exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hb0))
      · obtain ⟨⟨la, ha⟩, hA, hr⟩ := Option.map_eq_some_iff.mp hx
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨_, h2⟩ := iha _ _ hA
        simp only [NExpr.eval]
        exact ⟨Nat.zero_le _, (Nat.mod_le _ _).trans h2⟩
  | idx name i ih =>
      intro l h hx
      simp only [extremes] at hx
      split_ifs at hx with hm
      · obtain ⟨⟨li, hi'⟩, hI, hr⟩ := Option.map_eq_some_iff.mp hx
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨_, h2⟩ := ih _ _ hI
        refine ⟨Nat.zero_le _, ?_⟩
        rw [NExpr.eval_idx]
        simp only [NExpr.eval, ce_eval]
        exact le_tableMaximum _ (Nat.lt_succ_of_le h2)
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨le_refl _, le_refl _⟩
  | tableMax name bd ih =>
      intro l h hx
      simp only [extremes] at hx
      split_ifs at hx with hm
      · obtain ⟨⟨lb, hb⟩, hB, hr⟩ := Option.map_eq_some_iff.mp hx
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨_, h2⟩ := ih _ _ hB
        simp only [NExpr.eval]
        exact ⟨Nat.zero_le _, tableMaximum_mono _ h2⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨le_refl _, le_refl _⟩
  | ifLt x y a b _ _ _ _ =>
      intro l h hx
      simp only [extremes] at hx
      split_ifs at hx
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨le_refl _, le_refl _⟩
  | recBand a b c _ _ _ =>
      intro l h hx
      simp only [extremes] at hx
      split_ifs at hx
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨le_refl _, le_refl _⟩

theorem boundOver_sound {v : String} {lo hi x W : IdxExpr}
    (hlo : lo.eval σ aenv ≤ ScalarEnv.get σ v) (hhi : ScalarEnv.get σ v < hi.eval σ aenv)
    (h : boundOver v lo hi x = some W) : x.eval σ aenv ≤ W.eval σ aenv := by
  unfold boundOver at h
  split_ifs at h
  · cases h; exact le_refl _
  · obtain ⟨⟨l, hx⟩, hE, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ce_eval]
    exact (extremes_sound hlo hhi x l hx hE).2

end

/-- At a binder value in the range, every cursor's width is within the bound. -/
theorem boundCursors_sound {env : Env} {v : String} {lo hi : IdxExpr} {w W : Cursors}
    (hlo : env.eval lo ≤ env.eval (.var v)) (hhi : env.eval (.var v) < env.eval hi)
    (h : boundCursors v lo hi w = some W) :
    env.eval w.syn ≤ env.eval W.syn ∧ env.eval w.phys ≤ env.eval W.phys ∧
      env.eval w.logical ≤ env.eval W.logical ∧ env.eval w.records ≤ env.eval W.records := by
  unfold boundCursors at h
  split at h
  · rename_i s p l r hs hp hl hr
    cases h
    exact ⟨boundOver_sound hlo hhi hs, boundOver_sound hlo hhi hp, boundOver_sound hlo hhi hl,
      boundOver_sound hlo hhi hr⟩
  · cases h

end FormalRV.Compile.Passes.Layout
