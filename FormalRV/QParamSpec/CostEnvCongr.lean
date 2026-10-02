/-
  FormalRV.QParamSpec.CostEnvCongr — ★★★★★★
  **`Circ.costN?` DOES NOT READ ITS `VarEnv` ON A GROUND CIRCUIT.**

  ⚠⚠ **WHY THIS EXISTS, AND WHAT IT UNBLOCKS.**  `Grover.cost_call_forRange_sum` — the rule for a
  loop with a VARYING cell — takes TWO environments, and its cell hypothesis is

      hcell : ∀ k, (elabAt genv aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
                = some (x k)

  The cell is ELABORATED under `("k", …) :: eenv` but PRICED under `lenv`.  Every `<g>_cost` lemma
  in this tree is stated with ONE environment in both positions
  (`Circ.cost? env [] (elabAt … env …)`), so **none of them can instantiate `hcell`**.

  ★ That is invisible while the cell is a PRIMITIVE — `maPrepConst` / `maPrepMasked` price their
  `X` / `CX` cell by `rfl` at any environment, so they never meet it.  It bites the moment the cell
  is A CALL WITH A PROVED COST LEMMA, which is exactly the shape of
  `maModMultConst`, `maModMultInPlace`, `mmInPlace`, the `Windowed` / `UnaryLookup` fold rows and
  the paper lanes' `Σ`-valued blocks.  The refusal recorded against those rows as
  "needs `cost_unrollAsc_sum` at a cell that is itself a call — one step, not a rail hole" was
  wrong: it IS a rail hole, and this is it.

  ⚠ **THE HYPOTHESIS CANNOT BE "the term is closed".**  These rows live at a SYMBOLIC width, where
  `elabAt` produces `unrollAsc … (m+1)` and no kernel reduction finishes.  `isGround` is the right
  hypothesis precisely because it is PROVABLE there without being COMPUTABLE there —
  `Elab.isGround_unrollAsc` discharges it for an unrolled loop from a per-cell witness, which is
  what `Elab.lean` §7b′ says the decidable certificate cannot do.

  ★★ **THE PROOF IS A STRUCTURAL INDUCTION, NOT A COST INDUCTION.**  Nothing here walks a loop or
  re-derives a tally; it is the twin of `CircGround.applyNat_env_congr` and `denote_env_congr` at
  the `Cost` carrier.  `Circ.costN?` (`QParam/GateLang.lean:1997`) reads `env` in exactly three
  arms — `.Rz` (through `k.eval env aenv`), `.ite` (the predicate) and the loop bounds — and
  `isGround` makes `.ite`, `.call` and all three loop constructors `false` outright while forcing
  `isLitE` on `Rz`'s angle.  So every arm is either `rfl`, the induction hypothesis, or vacuous.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParam.Elab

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

private theorem cost_zero_add (a : Cost) : ({} : Cost) + a = a := by
  cases a
  show Cost.add {} _ = _
  simp [Cost.add]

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

/-- ★ **The kept parity node costs its ground body once**, read at any environment — the column a
resource row needs, with no table to unfold. -/
theorem costN?_keptParity (m : Nat) (env : VarEnv) (aenv : ArrEnv) (v : String) (n c : GExpr)
    (q : GPred) (b : Circ) (h : isGround (.cifPar v n c q b) = true) :
    (Circ.cifPar v n c q b).costN? m env aenv = b.costN? m env aenv := by
  rw [costN?_cifPar]
  exact costN?_env_congr b (isGround_cifPar_parts h).2.2.2.2 m _ env aenv


/-! ## THE GATE -/

#print axioms litE_eval_congr
#print axioms costN?_env_congr
#print axioms costN?_cifPar
#print axioms costN?_keptParity

end FormalRV.QParamSpec.CostEnvCongr
