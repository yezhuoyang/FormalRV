import FormalRV.QParamSpecPPM.Resources.ResourceIndexSoundness
import FormalRV.QParamSpecPPM.Resources.ReservedCostFold

/-!
# Soundness of the resource-expression emitter

This module gives one structural proof for the resource-expression emitter on resolved, scoped PPM:
`derive_value_local` and `derive_value` show that derived counts satisfy `Counts.Value` under
`ResourceInputs`. Every loop uses its actual binder values (`Counts.Value.interval`), and branches
reserve both alternatives. Unresolved calls and synthesis requests are refused, so a pending synthesis
profile cannot acquire a zero-error resource certificate through this theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

namespace FormalRV.QParamSpecPPM.ResourceExpressions

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open FormalRV.QParamSpec.QParamSpec ResourceUsage

/-- Count expressions read loop bounds, with each body checked in its shadowed context.
Operand indices and guard values do not affect reserved counts. Prefix-sum emission evaluates
both prefixes, so body input agreement is required for every natural binder value. -/
def ResourceInputs (env : VarEnv) (ae : ArrEnv) (context : Ctx) : QParamPPMAST → Prop
  | .app a b | .ite _ a b => ResourceInputs env ae context a ∧ ResourceInputs env ae context b
  | .cond _ b | .embed _ b => ResourceInputs env ae context b
  | .condNot _ b => ResourceInputs env ae context b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      IndexInputs env ae context lo ∧ IndexInputs env ae context hi ∧
        ∀ k : Nat, ResourceInputs ((v, k) :: env) ae (context.withVar v (k : ℂ)) b
  | .forRangeDown v hi b => IndexInputs env ae context hi ∧
      ∀ k : Nat, ResourceInputs ((v, k) :: env) ae (context.withVar v (k : ℂ)) b
  | _ => True

theorem IndexContext.resourceInputs (p : QParamPPMAST)
    {env : VarEnv} {ae : ArrEnv} {context : Ctx} (hc : IndexContext env ae context) :
    ResourceInputs env ae context p := by
  induction p generalizing env context with
  | app a b iha ihb | ite g a b iha ihb => exact ⟨iha hc, ihb hc⟩
  | cond g b ih | embed off b ih => exact ih hc
  | condNot g b ih => exact ih hc
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
    exact ⟨hc.inputs lo, hc.inputs hi, fun k ↦ ih (hc.withVar v k)⟩
  | forRangeDown v hi b ih => exact ⟨hc.inputs hi, fun k ↦ ih (hc.withVar v k)⟩
  | _ => trivial

def Counts.Value (de : DefEnv) (fuel : Nat) (context : Ctx) (c : Counts) (n : Cost) : Prop :=
  SExpr.evalF de fuel context c.meas = (n.meas : ℂ) ∧
  SExpr.evalF de fuel context c.frame = (n.frame : ℂ) ∧
  SExpr.evalF de fuel context c.magicT = (n.magicT : ℂ) ∧
  SExpr.evalF de fuel context c.synthEps = 0

private theorem add_value (de : DefEnv) (fuel : Nat) (context : Ctx) (a b : SExpr) :
    SExpr.evalF de fuel context (add a b) =
      SExpr.evalF de fuel context a + SExpr.evalF de fuel context b := by
  unfold add
  split <;> simp_all [evalF_lit_any, evalF_add_any]

theorem Counts.Value.add {de : DefEnv} {fuel : Nat} {context : Ctx}
    {a b : Counts} {x y : Cost} (ha : a.Value de fuel context x)
    (hb : b.Value de fuel context y) : (a.add b).Value de fuel context (x.add y) := by
  rcases ha with ⟨ha, hf, ht, he⟩
  rcases hb with ⟨hb, hg, hu, hd⟩
  simp only [Counts.Value, Counts.add, add_value, Cost.add, ha, hf, ht, he, hb, hg, hu, hd,
    Nat.cast_add, zero_add, and_self]

private theorem sum_fields (xs : List Cost) :
    (Cost.sum xs).meas = (xs.map Cost.meas).sum ∧
    (Cost.sum xs).frame = (xs.map Cost.frame).sum ∧
    (Cost.sum xs).magicT = (xs.map Cost.magicT).sum := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih => simp [Cost.sum, Cost.add, ih.1, ih.2.1, ih.2.2]

private def wrap (v : String) (lo hi : SExpr) : SExpr → SExpr
  | .lit 0 => .lit 0
  | e => interval v lo hi e

private theorem wrap_value (de : DefEnv) (fuel : Nat) (context : Ctx)
    (v : String) (lo hi body : SExpr) (l h : Nat) (g : Nat → Nat)
    (hl : SExpr.evalF de fuel context lo = (l : ℂ))
    (hh : SExpr.evalF de fuel context hi = (h : ℂ))
    (hb : ∀ k : Nat, SExpr.evalF de fuel (context.withVar v (k : ℂ)) body = (g k : ℂ)) :
    SExpr.evalF de fuel context (wrap v lo hi body) =
      ((((List.range (h - l)).map (fun k => g (l + k))).sum : Nat) : ℂ) := by
  by_cases hzero : body = .lit 0
  · subst body
    have hz : ∀ k, g k = 0 := by
      intro k
      have hk := hb k
      rw [evalF_lit_any] at hk
      exact_mod_cast hk.symm
    simp [wrap, hz, evalF_lit_any]
  · have hm : wrap v lo hi body =
        interval v lo hi body := by unfold wrap; split <;> simp_all
    rw [hm]
    exact interval_value de fuel context v lo hi body l h g hl hh hb

theorem Counts.Value.interval {de : DefEnv} {fuel : Nat} {context : Ctx}
    (v : String) (lo hi : SExpr) (c : Counts) (l h : Nat) (g : Nat → Cost)
    (hl : SExpr.evalF de fuel context lo = (l : ℂ))
    (hh : SExpr.evalF de fuel context hi = (h : ℂ))
    (hb : ∀ k : Nat, c.Value de fuel (context.withVar v (k : ℂ)) (g k)) :
    (c.interval v lo hi).Value de fuel context
      (Cost.sum ((List.range (h-l)).map (fun k ↦ g (l+k)))) := by
  unfold Counts.Value Counts.interval
  have hs := sum_fields ((List.range (h-l)).map (fun k ↦ g (l+k)))
  simp only [hs.1, hs.2.1, hs.2.2, List.map_map, Function.comp_def]
  refine ⟨wrap_value de fuel context v lo hi c.meas l h (fun k ↦ (g k).meas)
      hl hh (fun k ↦ (hb k).1),
    wrap_value de fuel context v lo hi c.frame l h (fun k ↦ (g k).frame)
      hl hh (fun k ↦ (hb k).2.1),
    wrap_value de fuel context v lo hi c.magicT l h (fun k ↦ (g k).magicT)
      hl hh (fun k ↦ (hb k).2.2.1), ?_⟩
  simpa using! wrap_value de fuel context v lo hi c.synthEps l h (fun _ ↦ 0)
    hl hh (fun k ↦ by simpa using! (hb k).2.2.2)

private theorem sum_reverse (xs : List Cost) : Cost.sum xs.reverse = Cost.sum xs := by
  have hm : (Cost.sum xs.reverse).meas = (Cost.sum xs).meas := by
    rw [(sum_fields _).1, (sum_fields _).1, List.map_reverse, List.sum_reverse]
  have hf : (Cost.sum xs.reverse).frame = (Cost.sum xs).frame := by
    rw [(sum_fields _).2.1, (sum_fields _).2.1, List.map_reverse, List.sum_reverse]
  have ht : (Cost.sum xs.reverse).magicT = (Cost.sum xs).magicT := by
    rw [(sum_fields _).2.2, (sum_fields _).2.2, List.map_reverse, List.sum_reverse]
  have ext : ∀ a b : Cost, a.meas = b.meas → a.frame = b.frame →
      a.magicT = b.magicT → a = b := by
    intro ⟨am, af, amt⟩ ⟨bm, bf, bmt⟩ hm hf ht
    cases hm; cases hf; cases ht; rfl
  exact ext _ _ hm hf ht

/-- The existing emitter is correct under agreement only on inputs used by its counts. -/
theorem derive_value_local (p : QParamPPMAST) (c : Counts) (generated : derive [] none p = .ok c)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (context : Ctx)
    (hc : ResourceInputs env ae context p) :
    supported p = true ∧ c.Value de fuel context (reserved env ae p) := by
  rw [ReservedCostFold.reserved_eq]
  induction p generalizing c env context with
  | nop | meas q r | measP ps r | frameP fr | parityC _ _ _ _ _ =>
    cases generated
    simp [supported, Counts.Value, ReservedCostFold.fold, evalF_lit_any]
  | prepMagic sp q =>
    cases sp <;> simp [derive] at generated
    all_goals cases generated; simp [supported, Counts.Value, ReservedCostFold.fold, evalF_lit_any]
  | app a b iha ihb | ite guard a b iha ihb =>
    cases ha : derive [] none a with
    | error err => simp [derive, ha, bind, Except.bind] at generated
    | ok ca =>
      cases hb : derive [] none b with
      | error err => simp [derive, ha, hb, bind, Except.bind] at generated
      | ok cb =>
        simp only [derive, ha, hb] at generated
        cases generated
        have xa := iha ca ha env context hc.1
        have xb := ihb cb hb env context hc.2
        exact ⟨by simp [supported, xa.1, xb.1], xa.2.add xb.2⟩
  | cond g b ih | embed off b ih => exact ih c generated env context hc
  | condNot g b ih => exact ih c generated env context hc
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
    cases hl : index lo <;> cases hh : index hi <;> cases hb : derive [] none b <;>
      simp [derive, hl, hh, hb, bind, Except.bind] at generated
    cases generated
    exact ⟨(ih _ hb _ _ (hc.2.2 0)).1,
      Counts.Value.interval v _ _ _ _ _ _ (index_value_local lo _ hl de fuel env ae context hc.1)
        (index_value_local hi _ hh de fuel env ae context hc.2.1)
        (fun k ↦ (ih _ hb _ _ (hc.2.2 k)).2)⟩
  | forRangeDown v hi b ih =>
    cases hh : index hi <;> cases hb : derive [] none b <;>
      simp [derive, hh, hb, bind, Except.bind] at generated
    cases generated
    refine ⟨(ih _ hb _ _ (hc.2 0)).1, ?_⟩
    rw [ReservedCostFold.fold, List.map_reverse, sum_reverse]
    simpa only [Nat.sub_zero, Nat.zero_add] using!
      Counts.Value.interval v (.lit 0) _ _ 0 _ _ (evalF_lit_any de fuel context 0)
        (index_value_local hi _ hh de fuel env ae context hc.1)
        (fun k ↦ (ih _ hb _ _ (hc.2 k)).2)
  | gate g | rot r | frameC fr | ppmRot ax an e m s t u f | call n a m =>
    simp [derive] at generated
  | prepAutoCcz q => simp [derive] at generated

/-- No program-specific resource induction is needed after the real synthesis/scoping pass.
The zero here is the residual request error: the compiler's already incurred approximation
error must still be added through its separate proved budget. -/
theorem derive_value (p : QParamPPMAST) (c : Counts) (generated : derive [] none p = .ok c)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (context : Ctx)
    (hc : IndexContext env ae context) :
    supported p = true ∧ c.Value de fuel context (reserved env ae p) :=
  derive_value_local p c generated de fuel env ae context (hc.resourceInputs p)

#verify_clean IndexContext.resourceInputs
#verify_clean Counts.Value.add
#verify_clean Counts.Value.interval
#verify_clean derive_value_local
#verify_clean derive_value

end FormalRV.QParamSpecPPM.ResourceExpressions
