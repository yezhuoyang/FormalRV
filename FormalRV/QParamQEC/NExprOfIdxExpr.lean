/-
  FormalRV.QParamQEC.NExprOfIdxExpr — **THE `.qec`/`.sysprog` BRIDGE INTO THE SHARED NORMAL FORM.**

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.4.  `IdxExpr` (`QParamQEC/IdxExpr.lean:56`) embeds
  into `NExpr` totally and comes back through `ofN`, which refuses the two constructors a `.qec`
  index has no spelling for (`ifLt`, `sum`).  `canon` is the canonical re-spelling of an index
  expression — the text the `.qec` and `.sysprog` emitters will print behind the `--canon` flag —
  and `canon_eval` is the theorem that it means the same thing in every environment.

  ★ ADDITIVE.  Nothing in `IdxExpr.lean` changes; this module is a leaf (plan §2.8, G1).
-/
import FormalRV.QParamQEC.IdxExpr
import FormalRV.Core.Symbolic.Poly

namespace FormalRV.Symbolic

open FormalRV.QEC.Parametric (IdxExpr)

/-- Total embedding. -/
def IdxExpr.toN : IdxExpr → NExpr
  | .lit n => .lit n
  | .var s => .var s
  | .add a b => .add (IdxExpr.toN a) (IdxExpr.toN b)
  | .sub a b => .sub (IdxExpr.toN a) (IdxExpr.toN b)
  | .mul a b => .mul (IdxExpr.toN a) (IdxExpr.toN b)
  | .pow a b => .pow (IdxExpr.toN a) (IdxExpr.toN b)
  | .arr nm i => .arr nm (IdxExpr.toN i)
  | .div a b => .div (IdxExpr.toN a) (IdxExpr.toN b)
  | .mod a b => .mod (IdxExpr.toN a) (IdxExpr.toN b)
  | .tableMax nm bound => .tableMax nm (IdxExpr.toN bound)

/-- The two table suppliers agree. -/
theorem tableOf_eq_getD (aenv : ArrEnv) (nm : String) :
    tableOf aenv nm = ((aenv.find? (fun p => p.1 == nm)).map Prod.snd).getD (fun _ => 0) := by
  unfold tableOf
  cases aenv.find? (fun p => p.1 == nm) <;> rfl

/-- The two `tableMaximum`s are the same function. -/
theorem tableMaximum_eq (t : Nat → Nat) :
    ∀ n, tableMaximum t n = IdxExpr.tableMaximum t n
  | 0 => rfl
  | n + 1 => by simp only [tableMaximum, IdxExpr.tableMaximum, tableMaximum_eq t n]

/-- ★ The embedding changes no value. -/
theorem IdxExpr.toN_eval (env : Env) (aenv : ArrEnv) :
    ∀ e : IdxExpr, (IdxExpr.toN e).eval env aenv = IdxExpr.eval env aenv e
  | .lit n => rfl
  | .var s => rfl
  | .add a b => by simp only [IdxExpr.toN, NExpr.eval, IdxExpr.eval, IdxExpr.toN_eval env aenv a, IdxExpr.toN_eval env aenv b]
  | .sub a b => by simp only [IdxExpr.toN, NExpr.eval, IdxExpr.eval, IdxExpr.toN_eval env aenv a, IdxExpr.toN_eval env aenv b]
  | .mul a b => by simp only [IdxExpr.toN, NExpr.eval, IdxExpr.eval, IdxExpr.toN_eval env aenv a, IdxExpr.toN_eval env aenv b]
  | .pow a b => by simp only [IdxExpr.toN, NExpr.eval, IdxExpr.eval, IdxExpr.toN_eval env aenv a, IdxExpr.toN_eval env aenv b]
  | .arr nm i => by
      simp only [IdxExpr.toN, NExpr.eval, IdxExpr.eval, IdxExpr.toN_eval env aenv i, tableOf_eq_getD]
  | .div a b => by simp only [IdxExpr.toN, NExpr.eval, IdxExpr.eval, IdxExpr.toN_eval env aenv a, IdxExpr.toN_eval env aenv b]
  | .mod a b => by simp only [IdxExpr.toN, NExpr.eval, IdxExpr.eval, IdxExpr.toN_eval env aenv a, IdxExpr.toN_eval env aenv b]
  | .tableMax nm bound => by
      simp only [IdxExpr.toN, NExpr.eval, IdxExpr.eval, IdxExpr.toN_eval env aenv bound,
        tableOf_eq_getD, tableMaximum_eq]

/-- Back to a `.qec` index; `ifLt` and `sum` have no spelling there. -/
def IdxExpr.ofN : NExpr → Option IdxExpr
  | .var s => some (.var s)
  | .lit n => some (.lit n)
  | .add a b => match IdxExpr.ofN a, IdxExpr.ofN b with | some x, some y => some (.add x y) | _, _ => none
  | .sub a b => match IdxExpr.ofN a, IdxExpr.ofN b with | some x, some y => some (.sub x y) | _, _ => none
  | .mul a b => match IdxExpr.ofN a, IdxExpr.ofN b with | some x, some y => some (.mul x y) | _, _ => none
  | .div a b => match IdxExpr.ofN a, IdxExpr.ofN b with | some x, some y => some (.div x y) | _, _ => none
  | .pow a b => match IdxExpr.ofN a, IdxExpr.ofN b with | some x, some y => some (.pow x y) | _, _ => none
  | .mod a b => match IdxExpr.ofN a, IdxExpr.ofN b with | some x, some y => some (.mod x y) | _, _ => none
  | .arr nm i => match IdxExpr.ofN i with | some x => some (.arr nm x) | none => none
  | .ifLt _ _ _ _ => none
  | .tableMax nm bound => match IdxExpr.ofN bound with | some x => some (.tableMax nm x) | none => none
  | .sum _ _ _ => none

/-- ★ Coming back changes no value either. -/
theorem IdxExpr.ofN_eval (env : Env) (aenv : ArrEnv) :
    ∀ (n : NExpr) (e : IdxExpr), IdxExpr.ofN n = some e →
      IdxExpr.eval env aenv e = n.eval env aenv := by
  intro n
  induction n with
  | var s => intro e h; cases h; rfl
  | lit k => intro e h; cases h; rfl
  | add a b iha ihb =>
      intro e h; simp only [IdxExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [IdxExpr.eval, NExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | sub a b iha ihb =>
      intro e h; simp only [IdxExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [IdxExpr.eval, NExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | mul a b iha ihb =>
      intro e h; simp only [IdxExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [IdxExpr.eval, NExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | div a b iha ihb =>
      intro e h; simp only [IdxExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [IdxExpr.eval, NExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | pow a b iha ihb =>
      intro e h; simp only [IdxExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [IdxExpr.eval, NExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | mod a b iha ihb =>
      intro e h; simp only [IdxExpr.ofN] at h; split at h
      · next x y hx hy => cases h; simp only [IdxExpr.eval, NExpr.eval, iha x hx, ihb y hy]
      · exact absurd h (by simp)
  | arr nm i ih =>
      intro e h; simp only [IdxExpr.ofN] at h; split at h
      · next x hx => cases h; simp only [IdxExpr.eval, NExpr.eval, ih x hx, tableOf_eq_getD]
      · exact absurd h (by simp)
  | ifLt x y a b => intro e h; simp [IdxExpr.ofN] at h
  | tableMax nm bound ih =>
      intro e h; simp only [IdxExpr.ofN] at h; split at h
      · next x hx =>
          cases h
          simp only [IdxExpr.eval, NExpr.eval, ih x hx, tableOf_eq_getD, tableMaximum_eq]
      · exact absurd h (by simp)
  | sum v bound body => intro e h; simp [IdxExpr.ofN] at h

/-- ★ The canonical re-spelling of a `.qec`/`.sysprog` index expression. -/
def IdxExpr.canon (e : IdxExpr) : Option IdxExpr :=
  IdxExpr.ofN (Poly.toExpr (norm (IdxExpr.toN e)))

/-- ★★ It means the same thing in every environment. -/
theorem IdxExpr.canon_eval (env : Env) (aenv : ArrEnv) (e e' : IdxExpr)
    (h : IdxExpr.canon e = some e') : IdxExpr.eval env aenv e' = IdxExpr.eval env aenv e := by
  unfold IdxExpr.canon at h
  rw [IdxExpr.ofN_eval env aenv _ _ h, FormalRV.Symbolic.canon_eval, IdxExpr.toN_eval]

/-- Two index expressions with one normal form agree everywhere. -/
theorem IdxExpr.eval_eq_of_norm_eq (a b : IdxExpr)
    (h : norm (IdxExpr.toN a) = norm (IdxExpr.toN b)) :
    ∀ (env : Env) (aenv : ArrEnv), IdxExpr.eval env aenv a = IdxExpr.eval env aenv b := by
  intro env aenv
  rw [← IdxExpr.toN_eval, ← IdxExpr.toN_eval]
  exact eq_of_norm_eq h env aenv

/-- A decided `≤` between two index expressions holds everywhere. -/
theorem IdxExpr.eval_le_of_norm_le (a b : IdxExpr)
    (h : Poly.le? (norm (IdxExpr.toN a)) (norm (IdxExpr.toN b)) = true) :
    ∀ (env : Env) (aenv : ArrEnv), IdxExpr.eval env aenv a ≤ IdxExpr.eval env aenv b := by
  intro env aenv
  rw [← IdxExpr.toN_eval, ← IdxExpr.toN_eval]
  exact le_of_norm_le h env aenv

end FormalRV.Symbolic
