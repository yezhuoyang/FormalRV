import FormalRV.QParamSpecPPM.GeneratedResourceColumn
import FormalRV.QParamSpecPPM.ApproximateObligation
import Lean.Meta.Reduce
import Lean.Elab.Tactic

/-! Reuse the semantic specification's parameter binding certificate for resource proofs.
Only syntactic input coverage remains to check; unrelated error arrays stay unconstrained. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FormalRV.QParamSpecPPM.ResourceExpressions

open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)

/-- Exact agreement on a declared set of names, allowing unrelated specification entries. -/
structure Bindings (vars arrays : List String) (env : VarEnv) (ae : ArrEnv) (c : Ctx) : Prop where
  scalars : ∀ name ∈ vars, c.lookupVar name = ((GExpr.var name).eval env ae : ℂ)
  tables : ∀ name ∈ arrays, ∀ k,
    c.lookupArr name k = ((GExpr.idx name (.lit k)).eval env ae : ℂ)

theorem Bindings.withVar {vars arrays : List String} {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : Bindings vars arrays env ae c) (v : String) (k : Nat) :
    Bindings (v :: vars) arrays ((v, k) :: env) ae (c.withVar v (k : ℂ)) := by
  constructor
  · intro name hn
    by_cases he : v = name
    · subst name; simp [Ctx.withVar, Ctx.lookupVar, nexpr_eval]
    · have hm : name ∈ vars := by simpa [List.mem_cons, Ne.symm he] using hn
      simpa [Ctx.withVar, Ctx.lookupVar, nexpr_eval, he] using h.scalars name hm
  · intro name hn i
    simpa only [Ctx.withVar, Ctx.lookupArr, nexpr_eval] using h.tables name hn i

/-- Coverage uses the language's existing free-variable and array-symbol collectors. -/
def IndexScope (vars arrays : List String) (e : GExpr) : Prop :=
  (∀ name ∈ e.freeVars [], name ∈ vars) ∧ (∀ name ∈ e.arrSyms, name ∈ arrays)

theorem Bindings.indexInputs {vars arrays : List String} {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : Bindings vars arrays env ae c) (e : GExpr) (hs : IndexScope vars arrays e) :
    IndexInputs env ae c e := by
  induction e with
  | var name => exact h.scalars name (hs.1 name (by simp [FormalRV.Symbolic.NExpr.freeVars]))
  | lit n => trivial
  | recBand lo hi stride ihlo ihhi ihstride => trivial
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb
  | div a b iha ihb | pow a b iha ihb | mod a b iha ihb =>
    refine ⟨iha ⟨?_, ?_⟩, ihb ⟨?_, ?_⟩⟩
    all_goals intro name hn
    · exact hs.1 name (by simp [FormalRV.Symbolic.NExpr.freeVars, hn])
    · exact hs.2 name (by simp [FormalRV.Symbolic.NExpr.arrSyms, hn])
    · exact hs.1 name (by simp [FormalRV.Symbolic.NExpr.freeVars, hn])
    · exact hs.2 name (by simp [FormalRV.Symbolic.NExpr.arrSyms, hn])
  | idx name i ih =>
    refine ⟨ih ⟨hs.1, ?_⟩, ?_⟩
    · intro other ho
      exact hs.2 other (by simp [FormalRV.Symbolic.NExpr.arrSyms, ho])
    · simpa [nexpr_eval] using h.tables name
        (hs.2 name (by simp [FormalRV.Symbolic.NExpr.arrSyms])) (i.eval env ae)
  | ifLt a b x y iha ihb ihx ihy =>
    refine ⟨iha ⟨?_, ?_⟩, ihb ⟨?_, ?_⟩, ihx ⟨?_, ?_⟩, ihy ⟨?_, ?_⟩⟩
    all_goals intro name hn
    all_goals first
    | exact hs.1 name (by simp [FormalRV.Symbolic.NExpr.freeVars, hn])
    | exact hs.2 name (by simp [FormalRV.Symbolic.NExpr.arrSyms, hn])

/-- Scope of the expressions actually emitted for operation counts, including loop shadowing. -/
def CountScope (vars arrays : List String) : QParamPPMAST → Prop
  | .app a b | .ite _ a b => CountScope vars arrays a ∧ CountScope vars arrays b
  | .cond _ b | .embed _ b => CountScope vars arrays b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      IndexScope vars arrays lo ∧ IndexScope vars arrays hi ∧ CountScope (v :: vars) arrays b
  | .forRangeDown v hi b => IndexScope vars arrays hi ∧ CountScope (v :: vars) arrays b
  | _ => True

theorem Bindings.resourceInputs {vars arrays : List String} {env : VarEnv} {ae : ArrEnv}
    {c : Ctx} (h : Bindings vars arrays env ae c) (p : QParamPPMAST)
    (hs : CountScope vars arrays p) : ResourceInputs env ae c p := by
  induction p generalizing vars env c with
  | app a b iha ihb | ite g a b iha ihb => exact ⟨iha h hs.1, ihb h hs.2⟩
  | cond g b ih | embed off b ih => exact ih h hs
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
    exact ⟨h.indexInputs lo hs.1, h.indexInputs hi hs.2.1,
      fun k ↦ ih (h.withVar v k) hs.2.2⟩
  | forRangeDown v hi b ih =>
    exact ⟨h.indexInputs hi hs.1, fun k ↦ ih (h.withVar v k) hs.2⟩
  | _ => trivial

theorem bindings_of_contextFor {dim : Nat} {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : ApproximateObligation.ContextFor dim env ae c) :
    Bindings (env.map Prod.fst) (ae.map Prod.fst) env ae c :=
  ⟨h.variablesAgree, fun name hn ↦ (h.arrays name hn).2⟩

/-- A proved semantic binding and syntactic count-input coverage discharge the generated
resource expressions for every evaluator fuel. No numerical resource premise is needed. -/
theorem derive_value_contextFor (p : QParamPPMAST) (counts : Counts)
    (generated : derive [] none p = .ok counts) (de : DefEnv) (fuel dim : Nat)
    (env : VarEnv) (ae : ArrEnv) (c : Ctx) (h : ApproximateObligation.ContextFor dim env ae c)
    (hs : CountScope (env.map Prod.fst) (ae.map Prod.fst) p) :
    ResourceUsage.supported p = true ∧ counts.Value de fuel c (ResourceUsage.reserved env ae p) :=
  derive_value_local p counts generated de fuel env ae c
    ((bindings_of_contextFor h).resourceInputs p hs)

/-- All count and layout input obligations reuse the already established semantic context. -/
theorem column_inputs_contextFor {dim : Nat} {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : ApproximateObligation.ContextFor dim env ae c) (p : QParamPPMAST)
    (ancWidth dataEnd : GExpr)
    (hp : CountScope (env.map Prod.fst) (ae.map Prod.fst) p)
    (ha : IndexScope (env.map Prod.fst) (ae.map Prod.fst) ancWidth)
    (hr : IndexScope (env.map Prod.fst) (ae.map Prod.fst) (ToCirc.mWidth p))
    (hd : IndexScope (env.map Prod.fst) (ae.map Prod.fst) dataEnd) :
    GeneratedResourceColumn.Inputs env ae c p ancWidth dataEnd :=
  let hb := bindings_of_contextFor h
  ⟨hb.resourceInputs p hp, hb.indexInputs ancWidth ha, hb.indexInputs (ToCirc.mWidth p) hr,
    hb.indexInputs dataEnd hd⟩

/- Reduce the real saved-stage syntax once, leaving symbolic arithmetic and contexts intact.
As in ProductionConditions, replacement requires definitional equality and the final term
is checked by the kernel. This neither evaluates a proposition natively nor supplies a proof. -/
open Lean Meta Elab Tactic in
elab "qppm_reduce_resource_syntax" : tactic => withMainContext do
  let g ← getMainGoal
  let original ← instantiateMVars (← g.getType)
  let target ← Meta.transform original (pre := fun e => do
    if ← isProof e then return .done e
    if !e.hasFVar && !e.hasMVar && !e.hasLooseBVars then
      let ty ← whnf (← inferType e)
      if ty.isConstOf ``QParamPPMAST || ty.isConstOf ``GExpr then
        return .done (← withTransparency .all <| reduce e false false true)
    return .continue)
  replaceMainGoal [← g.replaceTargetDefEq target]

#verify_clean Bindings.withVar
#verify_clean Bindings.indexInputs
#verify_clean Bindings.resourceInputs
#verify_clean bindings_of_contextFor
#verify_clean derive_value_contextFor
#verify_clean column_inputs_contextFor

end FormalRV.QParamSpecPPM.ResourceExpressions
