import FormalRV.QParam.Elab
import FormalRV.QParam.ExE_Loops
import FormalRV.Verifier.ProofGate

/-!
# Ground commands are independent of array tables

A fully elaborated command has literal indices, so its density lowering is independent of the
ambient tables. `ground_toBaseCom_arrays` states this independence. It transports array-free gadget
proofs into table-reading callers without proving their circuits again.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.QParam FormalRV.Shor.Program.GateLang

private theorem literal_eval_arrays (e : GExpr) (h : isLitE e = true)
    (env : VarEnv) (aenv benv : ArrEnv) : e.eval env aenv = e.eval env benv := by
  cases e <;> simp_all [isLitE, nexpr_eval]

/-- Ambient tables cannot affect density lowering after all indices are literal. -/
theorem ground_toBaseCom_arrays (dim : Nat) (aenv benv : ArrEnv) :
    ∀ c : Circ, isGround c = true → ∀ (env : VarEnv) (off : Nat),
      c.toBaseCom aenv dim env off = c.toBaseCom benv dim env off := by
  intro c
  induction c with
  | skip => intros; rfl
  | prim _ _ => intros; rfl
  | call _ _ => intro h; simp [isGround] at h
  | X q | H q =>
      intro h env off
      simp only [Circ.toBaseCom, literal_eval_arrays q h env aenv benv]
  | CX a b | Rz a b | measure a b =>
      intro h env off
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.toBaseCom, literal_eval_arrays a h.1 env aenv benv,
        literal_eval_arrays b h.2 env aenv benv]
  | CCX a b c =>
      intro h env off
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.toBaseCom, literal_eval_arrays a h.1.1 env aenv benv,
        literal_eval_arrays b h.1.2 env aenv benv, literal_eval_arrays c h.2 env aenv benv]
  | cif q b ih | embed q b ih =>
      intro h env off
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.toBaseCom, literal_eval_arrays q h.1 env aenv benv, ih h.2]
  | seq a b iha ihb =>
      intro h env off
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.toBaseCom, iha h.1, ihb h.2]
  | ctrl q b ih =>
      intro h env off
      simp only [isGround, Bool.and_eq_true] at h
      have hq := literal_eval_arrays q h.1 env aenv benv
      have hb := ih h.2 env off
      have peel (arr : ArrEnv) (c : Circ) (hc : ∀ t k, c ≠ .Rz t k) :
          (Circ.ctrl q c).toBaseCom arr dim env off =
            match c.toBaseCom arr dim env off with
            | some C => FormalRV.Framework.Com.control? (off + q.eval env arr) C
            | none => none := by
        cases c <;> first | rfl | exact absurd rfl (hc _ _)
      cases b with
      | Rz t k =>
          simp only [isGround, Bool.and_eq_true] at h
          simp only [Circ.toBaseCom, hq, literal_eval_arrays t h.2.1 env aenv benv,
            literal_eval_arrays k h.2.2 env aenv benv]
      | skip | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | call _ _ | prim _ _
      | cifPar _ _ _ _ _
      | ctrl _ _ | embed _ _ | ite _ _ _ | seq _ _
      | forRange _ _ _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
          rw [peel aenv _ (fun _ _ hc ↦ by cases hc),
            peel benv _ (fun _ _ hc ↦ by cases hc), hb, hq]
  | cifPar v n c q b ih =>
      intro h env off
      obtain ⟨hn, hc, hq, -, hb⟩ := isGround_cifPar_parts h
      have hck : ∀ k : Nat, c.eval ((v, k) :: env) aenv = c.eval ((v, k) :: env) benv :=
        fun k ↦ (hc k env aenv).trans (hc k env benv).symm
      have hqk : ∀ k : Nat, q.eval ((v, k) :: env) aenv = q.eval ((v, k) :: env) benv :=
        fun k ↦ (hq k env aenv).trans (hq k env benv).symm
      have hbk : ∀ k : Nat,
          b.toBaseCom aenv dim ((v, k) :: env) off = b.toBaseCom benv dim ((v, k) :: env) off :=
        fun _ ↦ ih hb _ off
      simp only [Circ.toBaseCom, literal_eval_arrays n hn env aenv benv, hck, hqk, hbk]
  | ite _ _ _ _ _ | forRange _ _ _ _ _ | forRangeH _ _ _ _ _ | forRangeDown _ _ _ _ =>
      intro h; simp [isGround] at h

#verify_clean ground_toBaseCom_arrays

end FormalRV.QParamSpec.Hoare
