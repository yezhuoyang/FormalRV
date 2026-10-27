import FormalRV.QParam.Elab

/-!
# The cost of a ground circuit does not read its environment

This module proves that `Circ.costN?` gives the same result in any `VarEnv` on a ground circuit
(`costN?_env_congr`), using `litE_eval_congr` for literal expressions. This lets a cost lemma stated with
one environment instantiate a loop rule's cell hypothesis, which prices under a different environment.
`costN?_cifPar` and `costN?_keptParity` show that a record-parity node `Circ.cifPar` costs its body once.

The loop rule `cost_call_forRange_sum` elaborates its cell under the loop binder pushed onto one
environment and prices it under another. A `<g>_cost` lemma states one environment in both positions,
so without this theorem it cannot discharge that cell hypothesis when the cell is itself a call.

The hypothesis is `isGround`, not closedness of the term: at a symbolic width `elabAt` produces an
`unrollAsc` that no kernel reduction finishes, yet `isGround_unrollAsc` proves groundness from a
per-cell witness. The proof is a structural induction, not a cost induction: `Circ.costN?` reads its
environment only in the `Rz` angle, the `ite` predicate and the loop bounds, and `isGround` rejects
`ite`, `call` and the three loop constructors and forces a literal `Rz` angle (`isLitE`).
-/

namespace FormalRV.QParamSpec.CostEnvCongr

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam

theorem litE_eval_congr (e : GExpr) (h : isLitE e = true)
    (e1 e2 : VarEnv) (aenv : ArrEnv) : e.eval e1 aenv = e.eval e2 aenv := by
  cases e <;> first | rfl | simp [isLitE] at h

theorem costN?_env_congr : ∀ (c : Circ), isGround c = true →
    ∀ (n : Nat) (e1 e2 : VarEnv) (aenv : ArrEnv),
      c.costN? n e1 aenv = c.costN? n e2 aenv := by
  intro c
  induction c with
  | skip => intro _ _ _ _ _; rfl
  | X q => intro _ _ _ _ _; rfl
  | CX a b => intro _ _ _ _ _; rfl
  | CCX a b c => intro _ _ _ _ _; rfl
  | H q => intro _ _ _ _ _; rfl
  | Rz q k =>
      intro h n e1 e2 aenv
      simp only [isGround, Bool.and_eq_true] at h
      show (match n with
            | 0 => some (rzCost (k.eval e1 aenv))
            | 1 => some (crzCost (k.eval e1 aenv))
            | m + 2 => some (rzCtrlCost m)) = _
      rw [litE_eval_congr k h.2 e1 e2 aenv]
      rfl
  | measure q c => intro _ _ _ _ _; rfl
  | prim nm args => intro _ _ _ _ _; rfl
  | call nm args m => intro h _ _ _ _; simp [isGround] at h
  | cif cc b ih =>
      intro h n e1 e2 aenv
      simp only [isGround, Bool.and_eq_true] at h
      show (if n == 0 then b.costN? 0 e1 aenv else none) = _
      rw [ih h.2 0 e1 e2 aenv]
      rfl
  | ctrl q b ih =>
      intro h n e1 e2 aenv
      simp only [isGround, Bool.and_eq_true] at h
      show b.costN? (n+1) e1 aenv = _
      rw [ih h.2 (n+1) e1 e2 aenv]
      rfl
  | embed o b ih =>
      intro h n e1 e2 aenv
      simp only [isGround, Bool.and_eq_true] at h
      show b.costN? n e1 aenv = _
      rw [ih h.2 n e1 e2 aenv]
      rfl
  | ite p a b iha ihb => intro h _ _ _ _; simp [isGround] at h
  | seq a b iha ihb =>
      intro h n e1 e2 aenv
      simp only [isGround, Bool.and_eq_true] at h
      show (match a.costN? n e1 aenv, b.costN? n e1 aenv with
            | some x, some y => some (x + y) | _, _ => none) = _
      rw [iha h.1 n e1 e2 aenv, ihb h.2 n e1 e2 aenv]
      rfl
  | forRange v lo hi b ih => intro h _ _ _ _; simp [isGround] at h
  | forRangeH v lo hi b ih => intro h _ _ _ _; simp [isGround] at h
  | forRangeDown v hi b ih => intro h _ _ _ _; simp [isGround] at h
  | cifPar v n c q b ih =>
      intro h m e1 e2 aenv
      have hb : isGround b = true := by simp only [isGround, Bool.and_eq_true] at h; exact h.2
      have hk : ∀ k : Nat, b.costN? m ((v, (GExpr.lit 0).eval e1 aenv + k) :: e1) aenv
          = b.costN? m ((v, (GExpr.lit 0).eval e2 aenv + k) :: e2) aenv :=
        fun _ ↦ ih hb m _ _ aenv
      simp only [Circ.costN?, hk]

/-- **A record parity costs its body once**, under the binder at `v = 0`, whatever its count,
records and selection (`costN?`'s one-trip arm). -/
theorem costN?_cifPar (m : Nat) (env : VarEnv) (aenv : ArrEnv) (v : String) (n c : GExpr)
    (q : GPred) (b : Circ) :
    (Circ.cifPar v n c q b).costN? m env aenv = b.costN? m ((v, 0) :: env) aenv := by
  change (match some ({} : Cost), b.costN? m ((v, 0) :: env) aenv with
    | some x, some y => some (x + y) | _, _ => none) = _
  cases b.costN? m ((v, 0) :: env) aenv with
  | none => rfl
  | some y => simp [cost_zero_add]

/-- **The kept parity node costs its ground body once**, read at any environment — the column a
resource row needs, with no table to unfold. -/
theorem costN?_keptParity (m : Nat) (env : VarEnv) (aenv : ArrEnv) (v : String) (n c : GExpr)
    (q : GPred) (b : Circ) (h : isGround (.cifPar v n c q b) = true) :
    (Circ.cifPar v n c q b).costN? m env aenv = b.costN? m env aenv := by
  rw [costN?_cifPar]
  exact costN?_env_congr b (isGround_cifPar_parts h).2.2.2.2 m _ env aenv


/-! ## The gate -/

#print axioms litE_eval_congr
#print axioms costN?_env_congr
#print axioms costN?_cifPar
#print axioms costN?_keptParity

end FormalRV.QParamSpec.CostEnvCongr
