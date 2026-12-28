import FormalRV.Descent.CoherentPPM

/-!
# The loop-pitch analysis of P6, verified

OCaml twin: `compiler/lib/syntax/prog.ml` §2b (`fold_e`, `extremes_e`, `bound_over_e`).

P6 lays loop trip `v` at `σ + (v − lo)·W`, where the pitch `W` must dominate the per-trip footprint
at every `v ∈ [lo, hi)`.  The production compiler finds `W` by an interval analysis over the
footprint expression: every constructor maps the binder's range `[lo, hi − 1]` to a range for its
value, using monotonicity (`+`, `·`, `^` in the base), antitonicity (`−` in its right operand), and
the facts `a / b ≤ a`, `a % b ≤ a`, `a % k < k`.

This module is that analysis, constructor for constructor, with its soundness theorem
`boundOver_spec`.  It is tighter than `ExprBounds.upperBound` (which ranges over `[0, hi)` and
bounds `a − b` by `a`); the artifacts are laid out with this one, so a validator that recomputes
them must use it.  `foldE` is the compiler's literal folding, which the analysis applies to its
input and output.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.QParam.GateLang

/-! ## §1. Literal folding (`Prog.fold_e`) -/

/-- `a + b` with both sides already folded. -/
def foldAdd : GExpr → GExpr → GExpr
  | .lit 0, y => y
  | x, .lit 0 => x
  | .lit m, .lit n => .lit (m + n)
  | x, y => .add x y

/-- `a − b` with both sides already folded (monus). -/
def foldSub : GExpr → GExpr → GExpr
  | x, .lit 0 => x
  | .lit m, .lit n => .lit (m - n)
  | x, y => .sub x y

/-- `a · b` with both sides already folded. -/
def foldMul : GExpr → GExpr → GExpr
  | .lit 0, _ => .lit 0
  | _, .lit 0 => .lit 0
  | .lit 1, y => y
  | x, .lit 1 => x
  | .lit m, .lit n => .lit (m * n)
  | x, y => .mul x y

/-- Fold literal arithmetic and the units of `+`, `−`, `·` — `Prog.fold_e`, arm for arm.  Every
other constructor is returned unchanged (its children are not visited). -/
def foldE : GExpr → GExpr
  | .add a b => foldAdd (foldE a) (foldE b)
  | .sub a b => foldSub (foldE a) (foldE b)
  | .mul a b => foldMul (foldE a) (foldE b)
  | e => e

theorem foldAdd_eval (env : VarEnv) (aenv : ArrEnv) (x y : GExpr) :
    (foldAdd x y).eval env aenv = x.eval env aenv + y.eval env aenv := by
  unfold foldAdd
  split <;> simp_all [FormalRV.Core.Symbolic.NExpr.eval]

theorem foldSub_eval (env : VarEnv) (aenv : ArrEnv) (x y : GExpr) :
    (foldSub x y).eval env aenv = x.eval env aenv - y.eval env aenv := by
  unfold foldSub
  split <;> simp_all [FormalRV.Core.Symbolic.NExpr.eval]

theorem foldMul_eval (env : VarEnv) (aenv : ArrEnv) (x y : GExpr) :
    (foldMul x y).eval env aenv = x.eval env aenv * y.eval env aenv := by
  unfold foldMul
  split <;> simp_all [FormalRV.Core.Symbolic.NExpr.eval]

/-- Folding preserves value. -/
theorem foldE_eval (env : VarEnv) (aenv : ArrEnv) :
    ∀ e : GExpr, (foldE e).eval env aenv = e.eval env aenv := by
  intro e
  induction e with
  | add a b iha ihb =>
      simp only [foldE, foldAdd_eval, iha, ihb, FormalRV.Core.Symbolic.NExpr.eval]
  | sub a b iha ihb =>
      simp only [foldE, foldSub_eval, iha, ihb, FormalRV.Core.Symbolic.NExpr.eval]
  | mul a b iha ihb =>
      simp only [foldE, foldMul_eval, iha, ihb, FormalRV.Core.Symbolic.NExpr.eval]
  | _ => rfl

theorem mem_freeVars_foldAdd {v : String} {x y : GExpr}
    (h : v ∈ (foldAdd x y).freeVars []) : v ∈ x.freeVars [] ∨ v ∈ y.freeVars [] := by
  unfold foldAdd at h
  split at h <;> simp_all [FormalRV.Core.Symbolic.NExpr.freeVars]

theorem mem_freeVars_foldSub {v : String} {x y : GExpr}
    (h : v ∈ (foldSub x y).freeVars []) : v ∈ x.freeVars [] ∨ v ∈ y.freeVars [] := by
  unfold foldSub at h
  split at h <;> simp_all [FormalRV.Core.Symbolic.NExpr.freeVars]

theorem mem_freeVars_foldMul {v : String} {x y : GExpr}
    (h : v ∈ (foldMul x y).freeVars []) : v ∈ x.freeVars [] ∨ v ∈ y.freeVars [] := by
  unfold foldMul at h
  split at h <;> simp_all [FormalRV.Core.Symbolic.NExpr.freeVars]

/-- Folding introduces no variable. -/
theorem freeVars_foldE {v : String} : ∀ {e : GExpr}, v ∉ e.freeVars [] → v ∉ (foldE e).freeVars []
  | .add a b, h => by
      intro hm
      rcases mem_freeVars_foldAdd hm with h' | h'
      · exact freeVars_foldE (fun ha => h (by simp [FormalRV.Core.Symbolic.NExpr.freeVars, ha])) h'
      · exact freeVars_foldE (fun hb => h (by simp [FormalRV.Core.Symbolic.NExpr.freeVars, hb])) h'
  | .sub a b, h => by
      intro hm
      rcases mem_freeVars_foldSub hm with h' | h'
      · exact freeVars_foldE (fun ha => h (by simp [FormalRV.Core.Symbolic.NExpr.freeVars, ha])) h'
      · exact freeVars_foldE (fun hb => h (by simp [FormalRV.Core.Symbolic.NExpr.freeVars, hb])) h'
  | .mul a b, h => by
      intro hm
      rcases mem_freeVars_foldMul hm with h' | h'
      · exact freeVars_foldE (fun ha => h (by simp [FormalRV.Core.Symbolic.NExpr.freeVars, ha])) h'
      · exact freeVars_foldE (fun hb => h (by simp [FormalRV.Core.Symbolic.NExpr.freeVars, hb])) h'
  | .var _, h => h
  | .lit _, h => h
  | .div _ _, h => h
  | .pow _ _, h => h
  | .mod _ _, h => h
  | .idx _ _, h => h
  | .ifLt _ _ _ _, h => h
  | .tableMax _ _, h => h
  | .recBand _ _ _, h => h

/-! ## §2. The interval analysis (`Prog.extremes_e`) -/

/-- `v` does not occur in `e`. -/
def notFree (v : String) (e : GExpr) : Bool := !((e.freeVars []).contains v)

theorem notFree_iff {v : String} {e : GExpr} : notFree v e = true ↔ v ∉ e.freeVars [] := by
  simp [notFree]

/-- `some (l, h)`: bounds on `e` over every trip `v ∈ [lo, hi)` — `Prog.extremes_e`, arm for arm.
(`boundOver` requires `lo`, `hi` to be free of `v`, which makes the bounds free of `v`.) -/
def extremes (v : String) (lo hi : GExpr) : GExpr → Option (GExpr × GExpr)
  | .lit n => some (.lit n, .lit n)
  | .var u => if u = v then some (lo, foldE (.sub hi (.lit 1))) else some (.var u, .var u)
  | .add a b =>
      match extremes v lo hi a, extremes v lo hi b with
      | some (la, ha), some (lb, hb) => some (.add la lb, .add ha hb)
      | _, _ => none
  | .mul a b =>
      match extremes v lo hi a, extremes v lo hi b with
      | some (la, ha), some (lb, hb) => some (.mul la lb, .mul ha hb)
      | _, _ => none
  | .sub a b =>
      match extremes v lo hi a, extremes v lo hi b with
      | some (la, ha), some (lb, hb) => some (.sub la hb, .sub ha lb)
      | _, _ => none
  | .div a b =>
      match extremes v lo hi a, extremes v lo hi b with
      | some (_, ha), some (lb, _) =>
          some (.lit 0, match foldE lb with
            | .lit k => if 0 < k then .div ha (.lit k) else ha
            | _ => ha)
      | _, _ => none
  | .pow a b =>
      if notFree v (.pow a b) then some (.pow a b, .pow a b)
      else if notFree v b then
        match extremes v lo hi a with
        | some (la, ha) => some (.pow la b, .pow ha b)
        | none => none
      else
        match a with
        | .lit k =>
            if 1 ≤ k then
              match extremes v lo hi b with
              | some (lb, hb) => some (.pow (.lit k) lb, .pow (.lit k) hb)
              | none => none
            else none
        | _ => none
  | .mod a b =>
      if notFree v (.mod a b) then some (.mod a b, .mod a b)
      else
        match extremes v lo hi a with
        | some (_, ha) =>
            match b with
            | .lit k =>
                if 1 ≤ k then
                  if closedE ha && decide (ha.eval [] [] < k - 1) then some (.lit 0, ha)
                  else some (.lit 0, .lit (k - 1))
                else some (.lit 0, ha)
            | _ => some (.lit 0, ha)
        | none => none
  | .ifLt x y a b =>
      if notFree v (.ifLt x y a b) then some (.ifLt x y a b, .ifLt x y a b)
      else
        match extremes v lo hi x, extremes v lo hi y, extremes v lo hi a, extremes v lo hi b with
        | some _, some _, some (_, ha), some (_, hb) => some (.lit 0, .add ha hb)
        | _, _, _, _ => none
  | .idx n i => if notFree v i then some (.idx n i, .idx n i) else none
  | .tableMax n b => if notFree v (.tableMax n b) then some (.tableMax n b, .tableMax n b) else none
  | .recBand l h s =>
      if notFree v (.recBand l h s) then some (.recBand l h s, .recBand l h s) else none

/-- **The pitch** — `Prog.bound_over_e`: a `v`-free `W` dominating `e` at every trip `v ∈ [lo,
hi)`. -/
def boundOver (v : String) (lo hi e : GExpr) : Option GExpr :=
  if notFree v e then some e
  else if !(notFree v lo) || !(notFree v hi) then none
  else (extremes v lo hi e).map fun p => foldE p.2

/-- What `extremes` promises: two `v`-free bounds holding at every trip. -/
def Brackets (v : String) (lo hi e l h : GExpr) : Prop :=
  v ∉ l.freeVars [] ∧ v ∉ h.freeVars [] ∧
    ∀ (env : VarEnv) (aenv : ArrEnv) (x : Nat), lo.eval env aenv ≤ x → x < hi.eval env aenv →
      l.eval env aenv ≤ e.eval ((v, x) :: env) aenv ∧ e.eval ((v, x) :: env) aenv ≤ h.eval env aenv

theorem Brackets.self {v : String} {lo hi e : GExpr} (h : v ∉ e.freeVars []) :
    Brackets v lo hi e e e := by
  refine ⟨h, h, fun env aenv x _ _ => ?_⟩
  rw [FormalRV.QParam.EmbedMap.eval_cons_notFree e v x env aenv h]
  exact ⟨le_rfl, le_rfl⟩

theorem not_mem_app {v : String} {xs ys : List String} (hx : v ∉ xs) (hy : v ∉ ys) :
    v ∉ xs ++ ys := by
  simp [hx, hy]

/-- **The interval analysis is sound.** -/
theorem extremes_spec {v : String} {lo hi : GExpr} (hlo : v ∉ lo.freeVars [])
    (hhi : v ∉ hi.freeVars []) :
    ∀ {e l h : GExpr}, extremes v lo hi e = some (l, h) → Brackets v lo hi e l h := by
  intro e
  induction e with
  | lit n =>
      intro l h he
      simp only [extremes, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Brackets.self (by simp [FormalRV.Core.Symbolic.NExpr.freeVars])
  | var u =>
      intro l h he
      simp only [extremes] at he
      split at he
      · rename_i huv
        subst huv
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨hlo, freeVars_foldE (by
          simp [FormalRV.Core.Symbolic.NExpr.freeVars, hhi]), fun env aenv x hx1 hx2 => ?_⟩
        rw [foldE_eval]
        simp [FormalRV.Core.Symbolic.NExpr.eval]
        omega
      · rename_i huv
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Brackets.self (by simp [Core.Symbolic.NExpr.freeVars]; exact fun h => huv h.symm)
  | add a b iha ihb =>
      intro l h he
      cases hA : extremes v lo hi a with
      | none => simp [extremes, hA] at he
      | some pa =>
      cases hB : extremes v lo hi b with
      | none => simp [extremes, hA, hB] at he
      | some pb =>
        obtain ⟨la, ha⟩ := pa
        obtain ⟨lb, hb⟩ := pb
        simp only [extremes, hA, hB, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨fla, fha, sa⟩ := iha hA
        obtain ⟨flb, fhb, sb⟩ := ihb hB
        refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars, fla, flb],
          by simp [FormalRV.Core.Symbolic.NExpr.freeVars, fha, fhb], fun env aenv x h1 h2 => ?_⟩
        obtain ⟨a1, a2⟩ := sa env aenv x h1 h2
        obtain ⟨b1, b2⟩ := sb env aenv x h1 h2
        simp only [FormalRV.Core.Symbolic.NExpr.eval]
        exact ⟨Nat.add_le_add a1 b1, Nat.add_le_add a2 b2⟩
  | mul a b iha ihb =>
      intro l h he
      cases hA : extremes v lo hi a with
      | none => simp [extremes, hA] at he
      | some pa =>
      cases hB : extremes v lo hi b with
      | none => simp [extremes, hA, hB] at he
      | some pb =>
        obtain ⟨la, ha⟩ := pa
        obtain ⟨lb, hb⟩ := pb
        simp only [extremes, hA, hB, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨fla, fha, sa⟩ := iha hA
        obtain ⟨flb, fhb, sb⟩ := ihb hB
        refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars, fla, flb],
          by simp [FormalRV.Core.Symbolic.NExpr.freeVars, fha, fhb], fun env aenv x h1 h2 => ?_⟩
        obtain ⟨a1, a2⟩ := sa env aenv x h1 h2
        obtain ⟨b1, b2⟩ := sb env aenv x h1 h2
        simp only [FormalRV.Core.Symbolic.NExpr.eval]
        exact ⟨Nat.mul_le_mul a1 b1, Nat.mul_le_mul a2 b2⟩
  | sub a b iha ihb =>
      intro l h he
      cases hA : extremes v lo hi a with
      | none => simp [extremes, hA] at he
      | some pa =>
      cases hB : extremes v lo hi b with
      | none => simp [extremes, hA, hB] at he
      | some pb =>
        obtain ⟨la, ha⟩ := pa
        obtain ⟨lb, hb⟩ := pb
        simp only [extremes, hA, hB, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨fla, fha, sa⟩ := iha hA
        obtain ⟨flb, fhb, sb⟩ := ihb hB
        refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars, fla, fhb],
          by simp [FormalRV.Core.Symbolic.NExpr.freeVars, fha, flb], fun env aenv x h1 h2 => ?_⟩
        obtain ⟨a1, a2⟩ := sa env aenv x h1 h2
        obtain ⟨b1, b2⟩ := sb env aenv x h1 h2
        simp only [FormalRV.Core.Symbolic.NExpr.eval]
        constructor <;> omega
  | div a b iha ihb =>
      intro l h he
      cases hA : extremes v lo hi a with
      | none => simp [extremes, hA] at he
      | some pa =>
      cases hB : extremes v lo hi b with
      | none => simp [extremes, hA, hB] at he
      | some pb =>
        obtain ⟨la, ha⟩ := pa
        obtain ⟨lb, hb⟩ := pb
        simp only [extremes, hA, hB, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨fla, fha, sa⟩ := iha hA
        obtain ⟨flb, fhb, sb⟩ := ihb hB
        refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars], ?_, fun env aenv x h1 h2 => ?_⟩
        · split
          · split <;> simp [FormalRV.Core.Symbolic.NExpr.freeVars, fha]
          · exact fha
        · obtain ⟨a1, a2⟩ := sa env aenv x h1 h2
          obtain ⟨b1, b2⟩ := sb env aenv x h1 h2
          refine ⟨Nat.zero_le _, ?_⟩
          simp only [FormalRV.Core.Symbolic.NExpr.eval]
          have hq : a.eval ((v, x) :: env) aenv / b.eval ((v, x) :: env) aenv ≤
              a.eval ((v, x) :: env) aenv := Nat.div_le_self _ _
          split
          · rename_i k hk
            split
            · rename_i hpos
              have hlb : lb.eval env aenv = k := by rw [← foldE_eval, hk]; rfl
              simp only [FormalRV.Core.Symbolic.NExpr.eval]
              calc a.eval ((v, x) :: env) aenv / b.eval ((v, x) :: env) aenv
                  ≤ a.eval ((v, x) :: env) aenv / k :=
                    Nat.div_le_div_left (by omega) hpos
                _ ≤ ha.eval env aenv / k := Nat.div_le_div_right a2
            · exact le_trans hq a2
          · exact le_trans hq a2
  | pow a b iha ihb =>
      intro l h he
      simp only [extremes] at he
      split at he
      · rename_i hnf
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Brackets.self (notFree_iff.1 hnf)
      · split at he
        · rename_i hnf hbf
          have hb := notFree_iff.1 hbf
          cases hA : extremes v lo hi a with
          | none => simp [hA] at he
          | some pa =>
            obtain ⟨la, ha⟩ := pa
            simp only [hA, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨fla, fha, sa⟩ := iha hA
            refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars, fla, hb],
              by simp [FormalRV.Core.Symbolic.NExpr.freeVars, fha, hb], fun env aenv x h1 h2 => ?_⟩
            obtain ⟨a1, a2⟩ := sa env aenv x h1 h2
            simp only [FormalRV.Core.Symbolic.NExpr.eval]
            rw [FormalRV.QParam.EmbedMap.eval_cons_notFree b v x env aenv hb]
            exact ⟨Nat.pow_le_pow_left a1 _, Nat.pow_le_pow_left a2 _⟩
        · rename_i hnf hbf
          split at he
          · rename_i k
            split at he
            · rename_i hk
              cases hB : extremes v lo hi b with
              | none => simp [hB] at he
              | some pb =>
                obtain ⟨lb, hb⟩ := pb
                simp only [hB, Option.some.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                obtain ⟨flb, fhb, sb⟩ := ihb hB
                refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars, flb],
                  by simp [FormalRV.Core.Symbolic.NExpr.freeVars, fhb], fun env aenv x h1 h2 => ?_⟩
                obtain ⟨b1, b2⟩ := sb env aenv x h1 h2
                simp only [FormalRV.Core.Symbolic.NExpr.eval]
                exact ⟨Nat.pow_le_pow_right (by omega) b1, Nat.pow_le_pow_right (by omega) b2⟩
            · simp at he
          · simp at he
  | mod a b iha ihb =>
      intro l h he
      simp only [extremes] at he
      split at he
      · rename_i hnf
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Brackets.self (notFree_iff.1 hnf)
      · cases hA : extremes v lo hi a with
        | none => simp [hA] at he
        | some pa =>
          obtain ⟨la, ha⟩ := pa
          obtain ⟨fla, fha, sa⟩ := iha hA
          simp only [hA] at he
          have hmod : ∀ (env : VarEnv) (aenv : ArrEnv) (x : Nat), lo.eval env aenv ≤ x →
              x < hi.eval env aenv →
              a.eval ((v, x) :: env) aenv % b.eval ((v, x) :: env) aenv ≤ ha.eval env aenv :=
            fun env aenv x h1 h2 => le_trans (Nat.mod_le _ _) (sa env aenv x h1 h2).2
          split at he
          · rename_i k _
            split at he
            · rename_i hk
              split at he
              · simp only [Option.some.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                exact ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars], fha,
                  fun env aenv x h1 h2 => ⟨Nat.zero_le _, hmod env aenv x h1 h2⟩⟩
              · simp only [Option.some.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars],
                  by simp [FormalRV.Core.Symbolic.NExpr.freeVars], fun env aenv x _ _ => ?_⟩
                refine ⟨Nat.zero_le _, ?_⟩
                simp only [FormalRV.Core.Symbolic.NExpr.eval]
                have hk0 : 0 < k := by omega
                have hlt := Nat.mod_lt (a.eval ((v, x) :: env) aenv) hk0
                omega
            · simp only [Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              exact ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars], fha,
                fun env aenv x h1 h2 => ⟨Nat.zero_le _, hmod env aenv x h1 h2⟩⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars], fha,
              fun env aenv x h1 h2 => ⟨Nat.zero_le _, hmod env aenv x h1 h2⟩⟩
  | ifLt x y a b ihx ihy iha ihb =>
      intro l h he
      simp only [extremes] at he
      split at he
      · rename_i hnf
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Brackets.self (notFree_iff.1 hnf)
      · split at he
        · rename_i _ _ _ _ la ha lb hb _ _ hA hB
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨_, fha, sa⟩ := iha hA
          obtain ⟨_, fhb, sb⟩ := ihb hB
          refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars],
            by simp [FormalRV.Core.Symbolic.NExpr.freeVars, fha, fhb], fun env aenv z h1 h2 => ?_⟩
          refine ⟨Nat.zero_le _, ?_⟩
          have a2 := (sa env aenv z h1 h2).2
          have b2 := (sb env aenv z h1 h2).2
          simp only [FormalRV.Core.Symbolic.NExpr.eval]
          split <;> omega
        · simp at he
  | idx n i ihi =>
      intro l h he
      simp only [extremes] at he
      split at he
      · rename_i hnf
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Brackets.self (by simpa [Core.Symbolic.NExpr.freeVars] using notFree_iff.1 hnf)
      · simp at he
  | tableMax n b ihb =>
      intro l h he
      simp only [extremes] at he
      split at he
      · rename_i hnf
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Brackets.self (notFree_iff.1 hnf)
      · simp at he
  | recBand l' h' s ihl ihh ihs =>
      intro l h he
      simp only [extremes] at he
      split at he
      · rename_i hnf
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Brackets.self (notFree_iff.1 hnf)
      · simp at he

/-- **The pitch is sound**: `v`-free, and it dominates `e` at every trip `lo + k`, `k < hi − lo`. -/
theorem boundOver_spec {v : String} {lo hi e W : GExpr} (h : boundOver v lo hi e = some W) :
    v ∉ W.freeVars [] ∧
      ∀ (env : VarEnv) (aenv : ArrEnv) (k : Nat), k < hi.eval env aenv - lo.eval env aenv →
        e.eval ((v, lo.eval env aenv + k) :: env) aenv ≤ W.eval env aenv := by
  unfold boundOver at h
  split at h
  · rename_i hnf
    have hf := notFree_iff.1 hnf
    cases Option.some.inj h
    exact ⟨hf, fun env aenv k _ =>
      (FormalRV.QParam.EmbedMap.eval_cons_notFree e v _ env aenv hf).le⟩
  · split at h
    · cases h
    · rename_i _ hlohi
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hlohi
      have hlo := notFree_iff.1 hlohi.1
      have hhi := notFree_iff.1 hlohi.2
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨l, hb⟩, hx, rfl⟩ := h
      obtain ⟨_, fhb, s⟩ := extremes_spec hlo hhi hx
      refine ⟨freeVars_foldE fhb, fun env aenv k hk => ?_⟩
      rw [foldE_eval]
      exact (s env aenv _ (Nat.le_add_right _ _) (by omega)).2

end FormalRV.Descent.Passes
