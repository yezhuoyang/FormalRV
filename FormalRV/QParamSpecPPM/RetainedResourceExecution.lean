import FormalRV.QParamSpecPPM.ReservedCostFold

/-! Resource projection of finite PPM executions with retained calls. Calls bind the actual
natural arguments against the first matching gadget. There is no zero-cost rule for missing
calls, exhausted fuel, unresolved synthesis, or unsupported magic states. Resource projection
does not admit operand indices, SSA, or capacity; those certificates remain separate. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RetainedResourceExecution

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr GPred VarEnv ArrEnv MapExpr)
open ResourceUsage

inductive Run (gs : List PPMGadget) (ae : ArrEnv) : VarEnv → QParamPPMAST → Cost → Prop
  | resolved (env : VarEnv) (p : QParamPPMAST) (ok : supported p = true)
      (choose : List Nat → Bool) : Run gs ae env p (costAt false choose env ae p)
  | app {env a b ca cb} : Run gs ae env a ca → Run gs ae env b cb →
      Run gs ae env (.app a b) (ca.add cb)
  | cond_run {env bit b c} : Run gs ae env b c → Run gs ae env (.cond bit b) c
  | cond_skip (env bit b) : Run gs ae env (.cond bit b) {}
  | embed {env off b c} : Run gs ae env b c → Run gs ae env (.embed off b) c
  | ite_true {env g a b c} : g.eval env ae = true → Run gs ae env a c →
      Run gs ae env (.ite g a b) c
  | ite_false {env g a b c} : g.eval env ae = false → Run gs ae env b c →
      Run gs ae env (.ite g a b) c
  | forRange {env v lo hi b} (cost : Nat → Cost)
      (body : ∀ k ∈ List.range (hi.eval env ae - lo.eval env ae),
        Run gs ae ((v, lo.eval env ae+k)::env) b (cost k)) :
      Run gs ae env (.forRange v lo hi b)
        (Cost.sum ((List.range (hi.eval env ae-lo.eval env ae)).map cost))
  | forRangeH {env v lo hi b} (cost : Nat → Cost)
      (body : ∀ k ∈ List.range (hi.eval env ae - lo.eval env ae),
        Run gs ae ((v, lo.eval env ae+k)::env) b (cost k)) :
      Run gs ae env (.forRangeH v lo hi b)
        (Cost.sum ((List.range (hi.eval env ae-lo.eval env ae)).map cost))
  | forRangeDown {env v hi b} (cost : Nat → Cost)
      (body : ∀ k ∈ (List.range (hi.eval env ae)).reverse,
        Run gs ae ((v, k)::env) b (cost k)) :
      Run gs ae env (.forRangeDown v hi b)
        (Cost.sum ((List.range (hi.eval env ae)).reverse.map cost))
  | call {env name args placement g c}
      (found : gs.find? (fun g ↦ g.name == name) = some g)
      (arity : g.params.length = args.length)
      (body : Run gs ae (g.params.zip (args.map (fun a ↦ a.eval env ae)) ++ env) g.body c) :
      Run gs ae env (.call name args placement) c

/-- On the old resolved fragment this relation obeys the already proved reservation bound. -/
theorem Run.le_reserved {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {p : QParamPPMAST} {cost : Cost} (run : Run gs ae env p cost)
    (ok : supported p = true) : cost.LE (reserved env ae p) := by
  induction run with
  | resolved env p _ choose => exact execution_le_reserved p env ae choose
  | app ha hb iha ihb =>
      simp only [supported, Bool.and_eq_true] at ok
      exact Cost.add_le (iha ok.1) (ihb ok.2)
  | cond_run h ih => exact ih ok
  | cond_skip => exact Cost.zero_le _
  | embed h ih => exact ih ok
  | ite_true guard h ih =>
      simp only [supported, Bool.and_eq_true] at ok
      exact Cost.le_add_left (ih ok.1)
  | ite_false guard h ih =>
      simp only [supported, Bool.and_eq_true] at ok
      exact Cost.le_add_right (ih ok.2)
  | forRange cost body ih | forRangeH cost body ih | forRangeDown cost body ih =>
      exact Cost.sum_map_le _ _ _ (fun k hk ↦ ih k hk ok)
  | call found arity body ih => simp [supported] at ok

def Budget (gs : List PPMGadget) (ae : ArrEnv) (env : VarEnv)
    (p : QParamPPMAST) (upper : Cost) : Prop :=
  ∀ cost, Run gs ae env p cost → cost.LE upper

theorem Budget.resolved (gs : List PPMGadget) (ae : ArrEnv) (env : VarEnv)
    (p : QParamPPMAST) (ok : supported p = true) :
    Budget gs ae env p (reserved env ae p) := fun _ run ↦ run.le_reserved ok

theorem Budget.app {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {a b : QParamPPMAST} {ca cb : Cost}
    (ha : Budget gs ae env a ca) (hb : Budget gs ae env b cb) :
    Budget gs ae env (.app a b) (ca.add cb) := by
  intro cost run
  cases run with
  | resolved _ _ ok choose =>
      simp only [supported, Bool.and_eq_true] at ok
      exact Cost.add_le (ha _ (.resolved _ _ ok.1 _)) (hb _ (.resolved _ _ ok.2 _))
  | app ra rb => exact Cost.add_le (ha _ ra) (hb _ rb)

theorem Budget.mono {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {p : QParamPPMAST} {a b : Cost} (h : Budget gs ae env p a) (le : a.LE b) :
    Budget gs ae env p b := by
  intro c run
  have hc := h c run
  exact ⟨hc.1.trans le.1, hc.2.1.trans le.2.1, hc.2.2.trans le.2.2⟩

theorem Budget.cond {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {bit : CSite} {p : QParamPPMAST} {c : Cost} (h : Budget gs ae env p c) :
    Budget gs ae env (.cond bit p) c := by
  intro cost run
  cases run with
  | resolved _ _ ok choose =>
      simp only [costAt, Bool.false_or]
      split
      · exact h _ (.resolved _ p ok _)
      · exact Cost.zero_le _
  | cond_run body => exact h _ body
  | cond_skip => exact Cost.zero_le _

theorem Budget.embed {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {off : GExpr} {p : QParamPPMAST} {c : Cost} (h : Budget gs ae env p c) :
    Budget gs ae env (.embed off p) c := by
  intro cost run
  cases run with
  | resolved _ _ ok choose => exact h _ (.resolved _ p ok _)
  | embed body => exact h _ body

/-- Parameter branch selection is exact, including for guards that stop recursive calls. -/
theorem Budget.ite {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {g : GPred} {a b : QParamPPMAST} {c : Cost}
    (branch : Budget gs ae env (if g.eval env ae then a else b) c) :
    Budget gs ae env (.ite g a b) c := by
  intro cost run
  cases run with
  | resolved _ _ ok choose =>
      simp only [supported, Bool.and_eq_true] at ok
      simp only [costAt, Bool.false_eq_true, if_false]
      cases hg : g.eval env ae <;> simp only [hg, if_true, if_false, Bool.false_eq_true] at branch ⊢
      · exact branch _ (.resolved _ _ ok.2 _)
      · exact branch _ (.resolved _ _ ok.1 _)
  | ite_true hg body =>
      simp only [hg, if_true] at branch
      exact branch _ body
  | ite_false hg body =>
      simp only [hg, Bool.false_eq_true, if_false] at branch
      exact branch _ body

theorem Budget.ite_reserved {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {g : GPred} {a b : QParamPPMAST} {ca cb : Cost}
    (ha : Budget gs ae env a ca) (hb : Budget gs ae env b cb) :
    Budget gs ae env (.ite g a b) (ca.add cb) := by
  apply Budget.ite
  split
  · exact ha.mono (Cost.le_add_left (Cost.le_refl ca))
  · exact hb.mono (Cost.le_add_right (Cost.le_refl cb))

theorem Budget.forRange {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {v : String} {lo hi : GExpr} {p : QParamPPMAST} (upper : Nat → Cost)
    (body : ∀ k ∈ List.range (hi.eval env ae-lo.eval env ae),
      Budget gs ae ((v, lo.eval env ae+k)::env) p (upper k)) :
    Budget gs ae env (.forRange v lo hi p)
      (Cost.sum ((List.range (hi.eval env ae-lo.eval env ae)).map upper)) := by
  intro cost run
  cases run with
  | resolved _ _ ok choose =>
      exact Cost.sum_map_le _ _ _ (fun k hk ↦ body k hk _ (.resolved _ p ok _))
  | forRange cost runs => exact Cost.sum_map_le _ _ _ (fun k hk ↦ body k hk _ (runs k hk))

theorem Budget.forRangeH {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {v : String} {lo hi : GExpr} {p : QParamPPMAST} (upper : Nat → Cost)
    (body : ∀ k ∈ List.range (hi.eval env ae-lo.eval env ae),
      Budget gs ae ((v, lo.eval env ae+k)::env) p (upper k)) :
    Budget gs ae env (.forRangeH v lo hi p)
      (Cost.sum ((List.range (hi.eval env ae-lo.eval env ae)).map upper)) := by
  intro cost run
  cases run with
  | resolved _ _ ok choose =>
      exact Cost.sum_map_le _ _ _ (fun k hk ↦ body k hk _ (.resolved _ p ok _))
  | forRangeH cost runs => exact Cost.sum_map_le _ _ _ (fun k hk ↦ body k hk _ (runs k hk))

theorem Budget.forRangeDown {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {v : String} {hi : GExpr} {p : QParamPPMAST} (upper : Nat → Cost)
    (body : ∀ k ∈ (List.range (hi.eval env ae)).reverse,
      Budget gs ae ((v, k)::env) p (upper k)) :
    Budget gs ae env (.forRangeDown v hi p)
      (Cost.sum ((List.range (hi.eval env ae)).reverse.map upper)) := by
  intro cost run
  cases run with
  | resolved _ _ ok choose =>
      exact Cost.sum_map_le _ _ _ (fun k hk ↦ body k hk _ (.resolved _ p ok _))
  | forRangeDown cost runs => exact Cost.sum_map_le _ _ _ (fun k hk ↦ body k hk _ (runs k hk))

/-- Encapsulate one actual call. The premise is the callee's proved body budget under
actual argument bindings, so recursive clients discharge it by decreasing-depth induction. -/
theorem Budget.call {gs : List PPMGadget} {ae : ArrEnv} {env : VarEnv}
    {name : String} {args : List GExpr} {placement : MapExpr} {g : PPMGadget} {c : Cost}
    (found : gs.find? (fun g ↦ g.name == name) = some g)
    (body : Budget gs ae (g.params.zip (args.map (fun a ↦ a.eval env ae)) ++ env) g.body c) :
    Budget gs ae env (.call name args placement) c := by
  intro cost run
  cases run with
  | resolved _ _ ok choose => simp [supported] at ok
  | call found' _ execution =>
      have heq := Option.some.inj (found'.symm.trans found)
      subst_vars
      exact body _ execution

#verify_clean Run.le_reserved
#verify_clean Budget.resolved
#verify_clean Budget.app
#verify_clean Budget.mono
#verify_clean Budget.cond
#verify_clean Budget.embed
#verify_clean Budget.ite
#verify_clean Budget.ite_reserved
#verify_clean Budget.forRange
#verify_clean Budget.forRangeH
#verify_clean Budget.forRangeDown
#verify_clean Budget.call

end FormalRV.QParamSpecPPM.RetainedResourceExecution
