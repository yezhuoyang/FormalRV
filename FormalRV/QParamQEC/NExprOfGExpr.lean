/-
  FormalRV.QParamQEC.NExprOfGExpr — **THE `.prog`/`.qppm` BRIDGE INTO THE SHARED NORMAL FORM.**

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.4.  `GExpr` (`QParam/GateLang.lean:40`) embeds into
  `NExpr` except for `recBand`, which reads a runtime register and is refused here exactly as
  `QParamQEC/OfGExpr.lean` refuses it.  `GExpr.eval`'s association-list environment is turned
  into the total function `NExpr.eval` takes, with the same `0` default for an unbound name.

  ★ ADDITIVE.  Nothing in `GateLang.lean` changes; this module is a leaf (plan §2.8, G1).
-/
import FormalRV.QParam.GateLang
import FormalRV.Core.Symbolic.Poly

namespace FormalRV.Symbolic

open FormalRV.Shor.Program.GateLang (GExpr VarEnv)

/-- The total environment a `VarEnv` denotes — `0` for an unbound name, as `GExpr.eval` decides. -/
def envOfVarEnv (env : VarEnv) : Env :=
  fun s => ((env.find? (fun p => p.1 == s)).map (·.2)).getD 0

/-- Lift a binary constructor over two optional operands. -/
def bin (f : NExpr → NExpr → NExpr) : Option NExpr → Option NExpr → Option NExpr
  | some a, some b => some (f a b)
  | _, _ => none

theorem bin_eq_some {f : NExpr → NExpr → NExpr} {x y : Option NExpr} {n : NExpr}
    (h : bin f x y = some n) : ∃ a b, x = some a ∧ y = some b ∧ n = f a b := by
  unfold bin at h
  split at h
  · next a b => exact ⟨a, b, rfl, rfl, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

/-- Embedding; `none` exactly on a record-band read. -/
def GExpr.toN : GExpr → Option NExpr
  | .var s => some (.var s)
  | .lit n => some (.lit n)
  | .add a b => bin NExpr.add (GExpr.toN a) (GExpr.toN b)
  | .sub a b => bin NExpr.sub (GExpr.toN a) (GExpr.toN b)
  | .mul a b => bin NExpr.mul (GExpr.toN a) (GExpr.toN b)
  | .div a b => bin NExpr.div (GExpr.toN a) (GExpr.toN b)
  | .pow a b => bin NExpr.pow (GExpr.toN a) (GExpr.toN b)
  | .mod a b => bin NExpr.mod (GExpr.toN a) (GExpr.toN b)
  | .idx n i => (GExpr.toN i).map (NExpr.arr n)
  | .ifLt x y a b =>
      match GExpr.toN x, GExpr.toN y, GExpr.toN a, GExpr.toN b with
      | some x', some y', some a', some b' => some (.ifLt x' y' a' b')
      | _, _, _, _ => none
  | .recBand _ _ _ => none

/-- ★ The embedding changes no value. -/
theorem GExpr.toN_eval (env : VarEnv) (aenv : ArrEnv) :
    ∀ (e : GExpr) (n : NExpr), GExpr.toN e = some n →
      n.eval (envOfVarEnv env) aenv = e.eval env aenv := by
  intro e
  induction e with
  | var s => intro n h; cases h; rfl
  | lit k => intro n h; cases h; rfl
  | add a b iha ihb =>
      intro n h
      obtain ⟨x, y, hx, hy, rfl⟩ := bin_eq_some h
      simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
  | sub a b iha ihb =>
      intro n h
      obtain ⟨x, y, hx, hy, rfl⟩ := bin_eq_some h
      simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
  | mul a b iha ihb =>
      intro n h
      obtain ⟨x, y, hx, hy, rfl⟩ := bin_eq_some h
      simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
  | div a b iha ihb =>
      intro n h
      obtain ⟨x, y, hx, hy, rfl⟩ := bin_eq_some h
      simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
  | pow a b iha ihb =>
      intro n h
      obtain ⟨x, y, hx, hy, rfl⟩ := bin_eq_some h
      simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
  | mod a b iha ihb =>
      intro n h
      obtain ⟨x, y, hx, hy, rfl⟩ := bin_eq_some h
      simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
  | idx nm i ih =>
      intro n h
      simp only [GExpr.toN, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp only [NExpr.eval, GExpr.eval, ih x hx]
      unfold tableOf
      cases aenv.find? (fun p => p.1 == nm) <;> rfl
  | ifLt x y a b ihx ihy iha ihb =>
      intro n h
      simp only [GExpr.toN] at h
      split at h
      · next x' y' a' b' hx hy ha hb =>
          cases h
          simp only [NExpr.eval, GExpr.eval, ihx x' hx, ihy y' hy, iha a' ha, ihb b' hb]
      · exact absurd h (by simp)
  | recBand lo hi st => intro n h; simp [GExpr.toN] at h

/-- Back to a program expression; `tableMax` and `sum` have no `.prog` spelling. -/
def GExpr.ofN : NExpr → Option GExpr
  | .var s => some (.var s)
  | .lit n => some (.lit n)
  | .add a b => match GExpr.ofN a, GExpr.ofN b with | some x, some y => some (.add x y) | _, _ => none
  | .sub a b => match GExpr.ofN a, GExpr.ofN b with | some x, some y => some (.sub x y) | _, _ => none
  | .mul a b => match GExpr.ofN a, GExpr.ofN b with | some x, some y => some (.mul x y) | _, _ => none
  | .div a b => match GExpr.ofN a, GExpr.ofN b with | some x, some y => some (.div x y) | _, _ => none
  | .pow a b => match GExpr.ofN a, GExpr.ofN b with | some x, some y => some (.pow x y) | _, _ => none
  | .mod a b => match GExpr.ofN a, GExpr.ofN b with | some x, some y => some (.mod x y) | _, _ => none
  | .arr n i => (GExpr.ofN i).map (GExpr.idx n)
  | .ifLt x y a b =>
      match GExpr.ofN x, GExpr.ofN y, GExpr.ofN a, GExpr.ofN b with
      | some x', some y', some a', some b' => some (.ifLt x' y' a' b')
      | _, _, _, _ => none
  | .tableMax _ _ => none
  | .sum _ _ _ => none

/-- ★ Coming back changes no value either. -/
theorem GExpr.ofN_eval (env : VarEnv) (aenv : ArrEnv) :
    ∀ (n : NExpr) (e : GExpr), GExpr.ofN n = some e →
      e.eval env aenv = n.eval (envOfVarEnv env) aenv := by
  intro n
  induction n with
  | var s => intro e h; cases h; rfl
  | lit k => intro e h; cases h; rfl
  | add a b iha ihb =>
      intro e h; simp only [GExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | sub a b iha ihb =>
      intro e h; simp only [GExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | mul a b iha ihb =>
      intro e h; simp only [GExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | div a b iha ihb =>
      intro e h; simp only [GExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | pow a b iha ihb =>
      intro e h; simp only [GExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | mod a b iha ihb =>
      intro e h; simp only [GExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [NExpr.eval, GExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | arr nm i ih =>
      intro e h
      simp only [GExpr.ofN, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp only [NExpr.eval, GExpr.eval, ih x hx]
      unfold tableOf
      cases aenv.find? (fun p => p.1 == nm) <;> rfl
  | ifLt x y a b ihx ihy iha ihb =>
      intro e h; simp only [GExpr.ofN] at h; split at h
      · next x' y' a' b' hx hy ha hb =>
          cases h
          simp only [NExpr.eval, GExpr.eval, ihx x' hx, ihy y' hy, iha a' ha, ihb b' hb]
      · exact absurd h (by simp)
  | tableMax nm bound => intro e h; simp [GExpr.ofN] at h
  | sum v bound body => intro e h; simp [GExpr.ofN] at h

/-- ★ The canonical re-spelling of a program expression. -/
def GExpr.canon (e : GExpr) : Option GExpr :=
  (GExpr.toN e).bind (fun n => GExpr.ofN (Poly.toExpr (norm n)))

/-- ★★ It means the same thing in every environment. -/
theorem GExpr.canon_eval (env : VarEnv) (aenv : ArrEnv) (e e' : GExpr)
    (h : GExpr.canon e = some e') : e'.eval env aenv = e.eval env aenv := by
  unfold GExpr.canon at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, he⟩ := h
  rw [GExpr.ofN_eval env aenv _ _ he, FormalRV.Symbolic.canon_eval, GExpr.toN_eval env aenv e n hn]

/-- Two program expressions with one normal form agree everywhere. -/
theorem GExpr.eval_eq_of_norm_eq (a b : GExpr) (na nb : NExpr)
    (ha : GExpr.toN a = some na) (hb : GExpr.toN b = some nb) (h : norm na = norm nb) :
    ∀ (env : VarEnv) (aenv : ArrEnv), a.eval env aenv = b.eval env aenv := by
  intro env aenv
  rw [← GExpr.toN_eval env aenv a na ha, ← GExpr.toN_eval env aenv b nb hb]
  exact eq_of_norm_eq h _ _

/-- A decided `≤` between two program expressions holds everywhere. -/
theorem GExpr.eval_le_of_norm_le (a b : GExpr) (na nb : NExpr)
    (ha : GExpr.toN a = some na) (hb : GExpr.toN b = some nb)
    (h : Poly.le? (norm na) (norm nb) = true) :
    ∀ (env : VarEnv) (aenv : ArrEnv), a.eval env aenv ≤ b.eval env aenv := by
  intro env aenv
  rw [← GExpr.toN_eval env aenv a na ha, ← GExpr.toN_eval env aenv b nb hb]
  exact le_of_norm_le h _ _

end FormalRV.Symbolic
