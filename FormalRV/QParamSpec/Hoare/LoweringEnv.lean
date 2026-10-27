import FormalRV.QParamSpec.Cost.CostEnvCongr
import FormalRV.Shor.Program.GateLangLower

/-!
# Ground lowering is independent of the variable environment

This module proves `toBaseCom_env_congr`: the final lowering of a ground circuit does not depend on the
variable environment. This connects per-iteration lowering facts to the parent environment of an
unrolled loop.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.CostEnvCongr (litE_eval_congr)

theorem toBaseCom_env_congr (c : Circ) (hg : isGround c = true) (dim : Nat)
    (aenv : ArrEnv) (e1 e2 : VarEnv) (off : Nat) :
    c.toBaseCom aenv dim e1 off = c.toBaseCom aenv dim e2 off := by
  induction c generalizing off e1 e2 with
  | skip => rfl
  | X q => simp only [Circ.toBaseCom, litE_eval_congr q hg e1 e2 aenv]
  | H q => simp only [Circ.toBaseCom, litE_eval_congr q hg e1 e2 aenv]
  | CX a b =>
    simp only [isGround, Bool.and_eq_true] at hg
    simp only [Circ.toBaseCom, litE_eval_congr a hg.1 e1 e2 aenv,
      litE_eval_congr b hg.2 e1 e2 aenv]
  | CCX a b c =>
    simp only [isGround, Bool.and_eq_true] at hg
    simp only [Circ.toBaseCom, litE_eval_congr a hg.1.1 e1 e2 aenv,
      litE_eval_congr b hg.1.2 e1 e2 aenv, litE_eval_congr c hg.2 e1 e2 aenv]
  | Rz q k =>
    simp only [isGround, Bool.and_eq_true] at hg
    simp only [Circ.toBaseCom, litE_eval_congr q hg.1 e1 e2 aenv,
      litE_eval_congr k hg.2 e1 e2 aenv]
  | measure q r =>
    simp only [isGround, Bool.and_eq_true] at hg
    simp only [Circ.toBaseCom, litE_eval_congr q hg.1 e1 e2 aenv,
      litE_eval_congr r hg.2 e1 e2 aenv]
  | cif q b ih =>
    simp only [isGround, Bool.and_eq_true] at hg
    simp only [Circ.toBaseCom, ih hg.2 e1 e2, litE_eval_congr q hg.1 e1 e2 aenv]
  | embed q b ih =>
    simp only [isGround, Bool.and_eq_true] at hg
    simp only [Circ.toBaseCom, ih hg.2 e1 e2, litE_eval_congr q hg.1 e1 e2 aenv]
  | seq a b iha ihb =>
    simp only [isGround, Bool.and_eq_true] at hg
    simp only [Circ.toBaseCom, iha hg.1 e1 e2, ihb hg.2 e1 e2]
  | ctrl q b ih =>
    simp only [isGround, Bool.and_eq_true] at hg
    by_cases hr : ∃ t k, b = .Rz t k
    · obtain ⟨t, k, rfl⟩ := hr
      have hb := hg.2
      simp only [isGround, Bool.and_eq_true] at hb
      simp only [Circ.toBaseCom, litE_eval_congr q hg.1 e1 e2 aenv,
        litE_eval_congr t hb.1 e1 e2 aenv, litE_eval_congr k hb.2 e1 e2 aenv]
    · have hn : ∀ t k : GExpr, b ≠ .Rz t k := fun t k he ↦ hr ⟨t, k, he⟩
      have hc (env : VarEnv) : (Circ.ctrl q b).toBaseCom aenv dim env off =
          match b.toBaseCom aenv dim env off with
          | some bc => Com.control? (off + q.eval env aenv) bc
          | none => none := by
        cases b <;> first | rfl | exact absurd rfl (hn _ _)
      rw [hc e1, hc e2, ih hg.2 e1 e2,
        litE_eval_congr q hg.1 e1 e2 aenv]
  | prim _ _ => rfl
  | call _ _ _ => simp [isGround] at hg
  | ite _ _ _ _ _ => simp [isGround] at hg
  | forRange _ _ _ _ _ => simp [isGround] at hg
  | forRangeH _ _ _ _ _ => simp [isGround] at hg
  | forRangeDown _ _ _ _ => simp [isGround] at hg
  | cifPar v n c q b ih =>
    obtain ⟨hn, hc, hq, -, hb⟩ := isGround_cifPar_parts hg
    have hck : ∀ k : Nat, c.eval ((v, k) :: e1) aenv = c.eval ((v, k) :: e2) aenv :=
      fun k ↦ (hc k e1 aenv).trans (hc k e2 aenv).symm
    have hqk : ∀ k : Nat, q.eval ((v, k) :: e1) aenv = q.eval ((v, k) :: e2) aenv :=
      fun k ↦ (hq k e1 aenv).trans (hq k e2 aenv).symm
    have hbk : ∀ (k o : Nat), b.toBaseCom aenv dim ((v, k) :: e1) o
        = b.toBaseCom aenv dim ((v, k) :: e2) o :=
      fun k o ↦ ih hb _ _ o
    simp only [Circ.toBaseCom, litE_eval_congr n hn e1 e2 aenv, hck, hqk, hbk]

#verify_clean toBaseCom_env_congr

end FormalRV.QParamSpec.Hoare
