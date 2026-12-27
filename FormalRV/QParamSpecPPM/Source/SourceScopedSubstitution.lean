import FormalRV.QParamSpecPPM.Source.SourceCallSubstitution
import FormalRV.QParam.EmbedIsAMap

/-!
# Source call substitution through loops and nested calls

This module extends source call substitution through all loop forms and resolved forward identity calls
(`forwardCalls`, `elab_literalize`, `call_id`). The source elaborator freezes actual arguments in the
caller, and symbolic substitution has the same elaboration when those expressions cannot be captured by
a callee loop binder (`Avoids`, `avoidsCheck`, `avoids_checked`). The map-substitution and free-variable
evaluation lemmas supply the binder facts. Nested calls need only resolve at this boundary: after their
arguments are frozen, both elaborations invoke exactly the same callee with exactly the same remaining
fuel.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SourceScopedSubstitution

open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.SourceCallSubstitution

def forwardCalls (gs : GadgetEnv) : Circ → Bool
  | .call name _ place => place.isId && (!isRev name && (gs.find name).isSome)
  | .seq a b | .ite _ a b => forwardCalls gs a && forwardCalls gs b
  | .cif _ b | .ctrl _ b | .embed _ b | .forRange _ _ _ b |
    .forRangeH _ _ _ b | .forRangeDown _ _ b | .cifPar _ _ _ _ b => forwardCalls gs b
  | _ => true

def Avoids (σ : List (String × GExpr)) (vars : List String) : Prop :=
  ∀ p ∈ σ, ∀ v ∈ p.2.freeVars [], v ∉ vars

def avoidsCheck (σ : List (String × GExpr)) (c : Circ) : Bool :=
  σ.all (fun p ↦ (p.2.freeVars []).all (fun v ↦ !c.loopBinders.contains v))

theorem avoids_checked (σ : List (String × GExpr)) (c : Circ)
    (h : avoidsCheck σ c = true) : Avoids σ c.loopBinders := by
  simpa [avoidsCheck, Avoids] using! h

theorem Avoids.mono {σ : List (String × GExpr)} {vs ws : List String}
    (h : Avoids σ vs) (hsub : ∀ v ∈ ws, v ∈ vs) : Avoids σ ws :=
  fun p hp v hv hm ↦ h p hp v hv (hsub v hm)

theorem Avoids.filter {σ : List (String × GExpr)} {vs : List String}
    (h : Avoids σ vs) (f : String × GExpr → Bool) : Avoids (σ.filter f) vs :=
  fun p hp ↦ h p (List.mem_filter.mp hp).1

theorem literalize_filter (env : VarEnv) (ae : ArrEnv) (v : String)
    (σ : List (String × GExpr)) :
    (literalize env ae σ).filter (fun p ↦ p.1 != v) =
      literalize env ae (σ.filter (fun p ↦ p.1 != v)) := by
  simp [literalize, List.filter_map, Function.comp_def]

theorem literalize_cons (env : VarEnv) (ae : ArrEnv) (v : String) (k : Nat)
    (σ : List (String × GExpr)) (h : ∀ p ∈ σ, v ∉ p.2.freeVars []) :
    literalize ((v, k) :: env) ae σ = literalize env ae σ := by
  apply List.map_congr_left
  intro p hp
  rw [EmbedMap.eval_cons_notFree p.2 v k env ae (h p hp)]

/-- Fuel is the actual source syntax depth. The checks exclude unresolved calls and
capture, rather than treating an opaque call or a captured expression as a harmless gate. -/
theorem elab_literalize (gs : GadgetEnv) (ae : ArrEnv) :
    ∀ (c : Circ) (σ : List (String × GExpr)),
      Avoids σ c.loopBinders → forwardCalls gs c = true →
      ∀ (fuel : Nat), depth c ≤ fuel → ∀ (env : VarEnv),
        elabAt gs ae fuel env (c.substE σ) =
          elabAt gs ae fuel env (c.substE (literalize env ae σ)) := by
  intro c
  induction c with
  | skip | X q | H q | Rz q k | CX q t | CCX q t u | measure q t | prim name args =>
    intro σ _ _ fuel hf env
    apply SourceCallSubstitution.elab_literalize gs ae env _ σ fuel rfl hf
  | seq a b iha ihb | ite p a b iha ihb =>
    intro σ hav hc fuel hf env
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      have hh : forwardCalls gs a = true ∧ forwardCalls gs b = true := by
        simpa only [forwardCalls, Bool.and_eq_true] using! hc
      have ha : depth a ≤ fuel := by simp only [depth] at hf; omega
      have hb : depth b ≤ fuel := by simp only [depth] at hf; omega
      have hsa := iha σ (hav.mono (fun v hv ↦ List.mem_append_left _ hv)) hh.1 fuel ha env
      have hsb := ihb σ (hav.mono (fun v hv ↦ List.mem_append_right _ hv)) hh.2 fuel hb env
      simp only [Circ.substE, elab_seq, elab_ite, pred_literalize env ae σ, hsa, hsb]
  | cif q b ih | ctrl q b ih | embed q b ih =>
    intro σ hav hc fuel hf env
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      have hb : depth b ≤ fuel := by simp only [depth] at hf; omega
      simp only [Circ.substE, elab_cif, elab_ctrl, elab_embed, eval_literalize env ae σ,
        ih σ hav hc fuel hb env]
  | call name args place =>
    intro σ _ hc fuel hf env
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      have hh : place.isId = true ∧ isRev name = false ∧ (gs.find name).isSome = true := by
        simpa [forwardCalls] using! hc
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hh.2.2
      simp only [Circ.substE]
      rw [elab_call_idM gs ae fuel env hg _ (MapExpr_isId_subst place σ hh.1) hh.2.1,
        elab_call_idM gs ae fuel env hg _
          (MapExpr_isId_subst place (literalize env ae σ) hh.1) hh.2.1]
      simp only [List.map_map, Function.comp_def, eval_literalize env ae σ]
  | forRange v lo hi b ih | forRangeH v lo hi b ih | forRangeDown v hi b ih =>
    intro σ hav hc fuel hf env
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      have hb : depth b ≤ fuel := by simp only [depth] at hf; omega
      have stable : ∀ p ∈ σ.filter (fun p ↦ p.1 != v), v ∉ p.2.freeVars [] := by
        intro p hp hv
        exact hav p (List.mem_filter.mp hp).1 v hv (List.mem_cons_self ..)
      have avoid : Avoids (σ.filter (fun p ↦ p.1 != v)) b.loopBinders :=
        (hav.mono (fun w hw ↦ List.mem_cons_of_mem v hw)).filter _
      simp only [Circ.substE, elab_forRange, elab_forRangeH, elab_forRangeDown,
        eval_literalize env ae σ, literalize_filter]
      congr 1
      funext k
      rw [ih _ avoid hc fuel hb _, literalize_cons env ae v _ _ stable]
  | cifPar v n c q b ih =>
    intro σ hav hc fuel hf env
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      have hb : depth b ≤ fuel := by simp only [depth] at hf; omega
      have stable : ∀ p ∈ σ.filter (fun p ↦ p.1 != v), v ∉ p.2.freeVars [] := by
        intro p hp hv
        exact hav p (List.mem_filter.mp hp).1 v hv (List.mem_cons_self ..)
      have avoid : Avoids (σ.filter (fun p ↦ p.1 != v)) b.loopBinders :=
        (hav.mono (fun w hw ↦ List.mem_cons_of_mem v hw)).filter _
      have hk1 : ∀ p ∈ σ.filter (fun p ↦ p.1 != v), p.1 ≠ v := by
        intro p hp
        simpa using! (List.mem_filter.mp hp).2
      have hk2 : ∀ p ∈ literalize env ae (σ.filter (fun p ↦ p.1 != v)), p.1 ≠ v := by
        intro p hp
        simp only [literalize, List.mem_map] at hp
        obtain ⟨p', hp', rfl⟩ := hp
        exact hk1 p' hp'
      have hv2 : ∀ p ∈ literalize env ae (σ.filter (fun p ↦ p.1 != v)), v ∉ p.2.freeVars [] := by
        intro p hp
        simp only [literalize, List.mem_map] at hp
        obtain ⟨p', _, rfl⟩ := hp
        simp [FormalRV.Symbolic.NExpr.freeVars]
      have hck : ∀ k : Nat, (c.subst (σ.filter (fun p ↦ p.1 != v))).eval ((v, k) :: env) ae
          = (c.subst (literalize env ae (σ.filter (fun p ↦ p.1 != v)))).eval ((v, k) :: env) ae :=
        fun k ↦ by
          rw [eval_literalize ((v, k) :: env) ae (σ.filter (fun p ↦ p.1 != v)) c,
            literalize_cons env ae v _ _ stable]
      have hqk : ∀ k : Nat, (q.subst (σ.filter (fun p ↦ p.1 != v))).eval ((v, k) :: env) ae
          = (q.subst (literalize env ae (σ.filter (fun p ↦ p.1 != v)))).eval ((v, k) :: env) ae :=
        fun k ↦ by
          rw [pred_literalize ((v, k) :: env) ae (σ.filter (fun p ↦ p.1 != v)) q,
            literalize_cons env ae v _ _ stable]
      simp only [Circ.substE, literalize_filter]
      rw [elab_cifPar, elab_cifPar, eval_literalize env ae σ n,
        parKeeps_substE v _ hk1 stable b, parKeeps_substE v _ hk2 hv2 b]
      by_cases hkp : parKeeps v b = true
      · rw [ite_eq_left hkp, ite_eq_left hkp, ih _ avoid hc fuel hb env]
        simp only [hck, hqk]
      · rw [ite_eq_right hkp, ite_eq_right hkp]
        congr 1
        funext k
        rw [hqk k, hck k, ih _ avoid hc fuel hb _, literalize_cons env ae v _ _ stable]

theorem call_id {gs : GadgetEnv} {ae : ArrEnv} {env : VarEnv} {dim off sf : Nat}
    {name : String} {g : GadgetDef} {Cs : BaseCom dim} (args : List GExpr)
    (hg : gs.find name = some g) (hforward : isRev name = false)
    (havoid : avoidsCheck (g.params.zip args) g.body = true)
    (hcalls : forwardCalls gs g.body = true) (hf : depth g.body ≤ sf)
    (h : SourceExecution.At gs sf ae dim env off
      (g.body.substE (g.params.zip args)) Cs) :
    SourceExecution.At gs (sf + 1) ae dim env off (.call name args MapExpr.idM) Cs := by
  apply SourceExecution.At.call_id args MapExpr.idM hg hforward rfl
  intro reader
  rw [← literalize_zip env ae g.params args,
    ← elab_literalize gs ae g.body (g.params.zip args) (avoids_checked _ _ havoid)
      hcalls sf hf env]
  exact h reader

#verify_clean avoids_checked
#verify_clean Avoids.mono
#verify_clean Avoids.filter
#verify_clean literalize_filter
#verify_clean literalize_cons
#verify_clean elab_literalize
#verify_clean call_id

end FormalRV.QParamSpecPPM.SourceScopedSubstitution
