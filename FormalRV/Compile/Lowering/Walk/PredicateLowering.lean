import FormalRV.Compile.Lowering.Walk.FactorCompilation
import FormalRV.QParamQEC.OfGExpr

/-!
# Semantics of the parameter-predicate translator

This module gives the exact semantics of the existing parameter-predicate translator, including table reads
and bit tests (`expression_shape`, `expression`, `sound`). Its Iverson bracket is the trip count of a retained
choice loop (`equal_bracket`, `positive_bracket`), and `scope_sound` restates soundness under a factor scope.
-/

namespace FormalRV.Compile.PredicateLowering

open FormalRV.Shor.Program.GateLang (GExpr GPred VarEnv ArrEnv)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC (ofGExpr ofGPred)
open FormalRV.QParamQEC.File (eqI ltI notI)

theorem expression_shape (source : GExpr) :
    (ofGExpr source).toOption = SourceIndex.lower source := by
  induction source with
  | var name | lit name | recBand _ _ _ => rfl
  | idx name index ih | tableMax name index ih =>
      simp only [ofGExpr, SourceIndex.lower, ← ih]
      cases ofGExpr index <;> rfl
  | add a b ia ib | sub a b ia ib | mul a b ia ib | div a b ia ib
  | mod a b ia ib | pow a b ia ib =>
      simp only [ofGExpr, SourceIndex.lower, ← ia, ← ib]
      cases ofGExpr a <;> cases ofGExpr b <;> rfl
  | ifLt x y a b ix iy ia ib =>
      simp only [ofGExpr, SourceIndex.lower, ← ix, ← iy, ← ia, ← ib]
      cases ofGExpr x <;> cases ofGExpr y <;> cases ofGExpr a <;> cases ofGExpr b <;> rfl

theorem expression (source : GExpr) (target : IdxExpr) (vars : VarEnv) (arrays : ArrEnv)
    (accepted : ofGExpr source = .ok target) :
    source.eval vars arrays = target.eval
      (fun name ↦ ((vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0) arrays :=
  SourceIndex.sound source target vars arrays (by rw [← expression_shape, accepted]; rfl)

theorem equal_bracket (x y : IdxExpr) (vars : String → Nat) (arrays : ArrEnv) :
    (eqI x y).eval vars arrays = if x.eval vars arrays = y.eval vars arrays then 1 else 0 := by
  simp only [eqI, nexpr_eval]
  split <;> omega

theorem positive_bracket (x : IdxExpr) (vars : String → Nat) (arrays : ArrEnv) :
    (ltI (.lit 0) x).eval vars arrays = if x.eval vars arrays = 0 then 0 else 1 := by
  simp only [ltI, nexpr_eval]
  split <;> omega

theorem sound (predicate : GPred) (target : IdxExpr) (vars : VarEnv) (arrays : ArrEnv)
    (accepted : ofGPred predicate = .ok target) :
    target.eval (fun name ↦ ((vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0)
      arrays = if predicate.eval vars arrays then 1 else 0 := by
  cases predicate with
  | isZero source =>
      cases he : ofGExpr source with
      | error message => simp [ofGPred, he, Except.bind, Bind.bind] at accepted
      | ok index =>
          simp [ofGPred, he, Except.bind, Bind.bind, Except.pure, Pure.pure] at accepted
          subst target
          simp only [equal_bracket, ← expression source index vars arrays he,
            nexpr_eval, GPred.eval, beq_iff_eq]
  | nonzero source =>
      cases he : ofGExpr source with
      | error message => simp [ofGPred, he, Except.bind, Bind.bind] at accepted
      | ok index =>
          simp [ofGPred, he, Except.bind, Bind.bind, Except.pure, Pure.pure] at accepted
          subst target
          simp only [positive_bracket, ← expression source index vars arrays he, GPred.eval]
          by_cases zero : source.eval vars arrays = 0 <;> simp [zero]
  | testBit source position =>
      cases he : ofGExpr source with
      | error message => simp [ofGPred, he, Except.bind, Bind.bind] at accepted
      | ok index =>
          cases hp : ofGExpr position with
          | error message => simp [ofGPred, he, hp, Except.bind, Bind.bind] at accepted
          | ok bit =>
              simp [ofGPred, he, hp, Except.bind, Bind.bind, Except.pure, Pure.pure] at accepted
              subst target
              simp only [equal_bracket, nexpr_eval, ← expression source index vars arrays he,
                ← expression position bit vars arrays hp, GPred.eval,
                Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

theorem scope_sound (scope : FactorCompilation.Scope env ctx cursor base exports)
    (accepted : ofGPred predicate = .ok target) :
    env.eval target = if predicate.eval ctx.env ctx.aenv then 1 else 0 := by
  have law := sound predicate target ctx.env ctx.aenv accepted
  simpa only [TranslationValidation.Environment.eval, scope.scalars, scope.arrays] using! law

#verify_clean expression_shape
#verify_clean expression
#verify_clean equal_bracket
#verify_clean positive_bracket
#verify_clean sound
#verify_clean scope_sound

end FormalRV.Compile.PredicateLowering
