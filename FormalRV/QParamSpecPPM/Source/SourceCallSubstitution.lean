import FormalRV.QParamSpecPPM.Source.SourceExecution
import FormalRV.Contract.Instances.CircSyntax

/-!
# Scalar substitution at a source call boundary

This module reuses the scalar substitution theorem at a source call boundary. The executable shape check
`binderFree` admits straight-line bodies, including classical guards and parameter branches, and rejects
loops and nested calls, which require a binder-aware bridge. `literalize` with `elab_literalize` and
`call_id` are the substitution results. No equation about quantum channels is an input to this proof.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SourceCallSubstitution

open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Framework FormalRV.Framework.BaseCom

def binderFree : Circ → Bool
  | .seq a b | .ite _ a b => binderFree a && binderFree b
  | .cif _ b | .ctrl _ b | .embed _ b => binderFree b
  | .call .. | .forRange .. | .forRangeH .. | .forRangeDown .. | .cifPar .. => false
  | _ => true

def literalize (env : VarEnv) (ae : ArrEnv) (σ : List (String × GExpr)) :=
  σ.map (fun p ↦ (p.1, GExpr.lit (p.2.eval env ae)))

theorem eval_literalize (env : VarEnv) (ae : ArrEnv) (σ : List (String × GExpr))
    (e : GExpr) : (e.subst σ).eval env ae =
      (e.subst (literalize env ae σ)).eval env ae := by
  simp only [FormalRV.Contract.CircIR.eval_subst, literalize, List.map_map,
    Function.comp_def, nexpr_eval]

theorem pred_literalize (env : VarEnv) (ae : ArrEnv) (σ : List (String × GExpr))
    (p : GPred) : (p.subst σ).eval env ae =
      (p.subst (literalize env ae σ)).eval env ae := by
  simp only [FormalRV.Contract.CircIR.eval_subst_pred, literalize, List.map_map,
    Function.comp_def, nexpr_eval]

theorem literalize_zip (env : VarEnv) (ae : ArrEnv) (params : List String)
    (args : List GExpr) : literalize env ae (params.zip args) =
      params.zip (args.map (fun e ↦ GExpr.lit (e.eval env ae))) := by
  induction params generalizing args with
  | nil => rfl
  | cons p ps ih =>
    cases args with
    | nil => rfl
    | cons a rest =>
      simpa [literalize] using!
        congrArg (List.cons (p, GExpr.lit (a.eval env ae))) (ih rest)

/-- Literalization agrees at every sufficient fuel; free caller parameters remain in the
caller environment. This covers symbolic argument expressions, rather than just literals. -/
theorem elab_literalize (gs : GadgetEnv) (ae : ArrEnv) (env : VarEnv)
    (c : Circ) (σ : List (String × GExpr)) (fuel : Nat)
    (hc : binderFree c = true) (hf : depth c ≤ fuel) :
    elabAt gs ae fuel env (c.substE σ) =
      elabAt gs ae fuel env (c.substE (literalize env ae σ)) := by
  induction c generalizing fuel with
  | skip => cases fuel <;> rfl
  | X q | H q | Rz q k | CX q t | CCX q t u | measure q t =>
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      simp only [Circ.substE, elab_X, elab_H, elab_Rz, elab_CX, elab_CCX, elab_measure,
        eval_literalize env ae σ]
  | prim name args =>
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      simp only [Circ.substE, elab_prim, List.map_map, Function.comp_def,
        eval_literalize env ae σ]
  | seq a b iha ihb | ite p a b iha ihb =>
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      have hh : binderFree a = true ∧ binderFree b = true := by
        simpa only [binderFree, Bool.and_eq_true] using! hc
      have ha : depth a ≤ fuel := by simp only [depth] at hf; omega
      have hb : depth b ≤ fuel := by simp only [depth] at hf; omega
      simp only [Circ.substE, elab_seq, elab_ite, pred_literalize env ae σ,
        iha fuel hh.1 ha, ihb fuel hh.2 hb]
  | cif q b ih | ctrl q b ih | embed q b ih =>
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      have hb : depth b ≤ fuel := by simp only [depth] at hf; omega
      simp only [Circ.substE, elab_cif, elab_ctrl, elab_embed, eval_literalize env ae σ,
        ih fuel hc hb]
  | call => simp [binderFree] at hc
  | forRange => simp [binderFree] at hc
  | forRangeH => simp [binderFree] at hc
  | forRangeDown => simp [binderFree] at hc
  | cifPar => simp [binderFree] at hc

/-- The actual source lookup and forward-call rule discharge the semantic call pin. -/
theorem call_id {gs : GadgetEnv} {ae : ArrEnv} {env : VarEnv} {dim off sf : Nat}
    {name : String} {g : GadgetDef} {Cs : BaseCom dim} (args : List GExpr)
    (hg : gs.find name = some g) (hforward : isRev name = false)
    (hshape : binderFree g.body = true) (hf : depth g.body ≤ sf)
    (h : SourceExecution.At gs sf ae dim env off
      (g.body.substE (g.params.zip args)) Cs) :
    SourceExecution.At gs (sf + 1) ae dim env off (.call name args MapExpr.idM) Cs := by
  apply SourceExecution.At.call_id args MapExpr.idM hg hforward rfl
  intro reader
  rw [← literalize_zip env ae g.params args,
    ← elab_literalize gs ae env g.body (g.params.zip args) sf hshape hf]
  exact h reader

#verify_clean eval_literalize
#verify_clean pred_literalize
#verify_clean literalize_zip
#verify_clean elab_literalize
#verify_clean call_id

end FormalRV.QParamSpecPPM.SourceCallSubstitution
