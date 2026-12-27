import FormalRV.QParamSpecPPM.Resources.ResourceDerivationSoundness
import FormalRV.QParamSpecPPM.Production.ProductionSavedFrontend

/-!
# Resource-function applications

This module shows that resource-function applications reuse the count proof of the actual scoped body.
`Functions.apply` applies a resource function and `Functions.Definitions` relates it to the definition
environment, which is checked by first-match lookup; arguments use the natural-index translation
(`bindArguments`, `arguments_value`), and each function application consumes one unit of evaluator
fuel. The results are `Functions.apply_value`, `derive_call` and `Functions.apply_operation_value`.
These lemmas do not assume the value of a resource function or a replacement instruction tree.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceExpressions

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec

def Functions.apply (f : Functions) (args : List SExpr) : Counts :=
  ⟨.app f.meas args, .app f.frame args, .app f.magicT args,
    if f.synthesis then .app f.synthEps args else .lit 0⟩

/-- All four bodies are the expressions emitted from the same resolved instruction body.
First-match pins detect shadowing, swapped functions and parameter-list changes. -/
def Functions.Definitions (f : Functions) (de : DefEnv) (c : Counts) : Prop :=
  de.find? (fun p ↦ p.1 == f.meas) = some (f.meas, { params := f.params, body := c.meas }) ∧
  de.find? (fun p ↦ p.1 == f.frame) = some (f.frame, { params := f.params, body := c.frame }) ∧
  de.find? (fun p ↦ p.1 == f.magicT) = some (f.magicT, { params := f.params, body := c.magicT }) ∧
  de.find? (fun p ↦ p.1 == f.synthEps) =
    some (f.synthEps, { params := f.params, body := c.synthEps })

def bindArguments (params : List String) (args : List GExpr)
    (env : VarEnv) (ae : ArrEnv) (context : Ctx) : Ctx :=
  { context with vars := params.zip (args.map (fun a ↦ (a.eval env ae : ℂ))) ++ context.vars }

theorem arguments_value (args : List GExpr) (translated : List SExpr)
    (emitted : args.mapM index = .ok translated)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (context : Ctx)
    (hc : ∀ a ∈ args, IndexInputs env ae context a) :
    translated.map (SExpr.evalF de fuel context) =
      args.map (fun a ↦ (a.eval env ae : ℂ)) := by
  induction args generalizing translated with
  | nil => cases emitted; rfl
  | cons a args ih =>
    cases ha : index a <;> cases hs : args.mapM index <;>
      simp [List.mapM_cons, ha, hs, bind, Except.bind] at emitted
    cases emitted
    simp only [List.map_cons]
    exact congrArg₂ List.cons
      (index_value_local a _ ha de fuel env ae context (hc a (by simp)))
      (ih _ hs (fun a h ↦ hc a (by simp [h])))

/-- Encapsulation of a generated body proof. No correctness premise for the called numerical
functions is needed: their actual definitions, argument bindings and fuel are unfolded here. -/
theorem Functions.apply_value (f : Functions) (de : DefEnv) (body : QParamPPMAST)
    (c : Counts) (generated : derive [] none body = .ok c)
    (definitions : f.Definitions de c) (args : List GExpr) (translated : List SExpr)
    (emitted : args.mapM index = .ok translated) (arity : f.params.length = args.length)
    (fuel : Nat) (env localEnv : VarEnv) (ae : ArrEnv) (context : Ctx)
    (ha : ∀ a ∈ args, IndexInputs env ae context a)
    (hc : ResourceInputs localEnv ae (bindArguments f.params args env ae context) body) :
    ResourceUsage.supported body = true ∧
      (f.apply translated).Value de (fuel+1) context (ResourceUsage.reserved localEnv ae body) ∧
      (f.params.zip (args.map (fun a ↦ (a.eval env ae : ℂ)))).length = f.params.length := by
  obtain ⟨hs, hv⟩ := derive_value_local body c generated de fuel localEnv ae
    (bindArguments f.params args env ae context) hc
  have hav := arguments_value args translated emitted de fuel env ae context ha
  refine ⟨hs, ?_, by simp [List.length_zip, arity]⟩
  unfold Functions.apply Counts.Value
  rw [evalF_app_any _ _ _ _ _ _ _ definitions.1,
    evalF_app_any _ _ _ _ _ _ _ definitions.2.1,
    evalF_app_any _ _ _ _ _ _ _ definitions.2.2.1]
  simp only [hav]
  refine ⟨hv.1, hv.2.1, hv.2.2.1, ?_⟩
  split
  · rw [evalF_app_any _ _ _ _ _ _ _ definitions.2.2.2, hav]
    exact hv.2.2.2
  · simp only [evalF_lit_any, Nat.cast_zero]

/-- The existing emitter's call branch selects the same function entry and checks arity. -/
theorem derive_call (functions : List Functions) (f : Functions) (name : String)
    (args : List GExpr) (translated : List SExpr) (place : MapExpr)
    (selected : functions.find? (fun f ↦ f.unit == name) = some f)
    (arity : f.params.length = args.length) (emitted : args.mapM index = .ok translated) :
    derive functions none (.call name args place) = .ok (f.apply translated) := by
  simp [derive, selected, arity, emitted, Functions.apply]

/-- The existing emitter can leave residual synthesis error as literal zero. Such a call
requires only the three numerical definitions it actually invokes. -/
theorem Functions.apply_operation_value (f : Functions) (de : DefEnv) (body : QParamPPMAST)
    (c : Counts) (generated : derive [] none body = .ok c)
    (hm : de.find? (fun p ↦ p.1 == f.meas) =
      some (f.meas, { params := f.params, body := c.meas }))
    (hf : de.find? (fun p ↦ p.1 == f.frame) =
      some (f.frame, { params := f.params, body := c.frame }))
    (ht : de.find? (fun p ↦ p.1 == f.magicT) =
      some (f.magicT, { params := f.params, body := c.magicT }))
    (noSynthesis : f.synthesis = false) (args : List GExpr) (translated : List SExpr)
    (emitted : args.mapM index = .ok translated) (arity : f.params.length = args.length)
    (fuel : Nat) (env localEnv : VarEnv) (ae : ArrEnv) (context : Ctx)
    (ha : ∀ a ∈ args, IndexInputs env ae context a)
    (hc : ResourceInputs localEnv ae (bindArguments f.params args env ae context) body) :
    ResourceUsage.supported body = true ∧
      (f.apply translated).Value de (fuel+1) context (ResourceUsage.reserved localEnv ae body) ∧
      (f.params.zip (args.map (fun a ↦ (a.eval env ae : ℂ)))).length = f.params.length := by
  obtain ⟨hs, hv⟩ := derive_value_local body c generated de fuel localEnv ae
    (bindArguments f.params args env ae context) hc
  have hav := arguments_value args translated emitted de fuel env ae context ha
  refine ⟨hs, ?_, by simp [List.length_zip, arity]⟩
  unfold Functions.apply Counts.Value
  rw [evalF_app_any _ _ _ _ _ _ _ hm, evalF_app_any _ _ _ _ _ _ _ hf,
    evalF_app_any _ _ _ _ _ _ _ ht]
  simp only [hav, noSynthesis, Bool.false_eq_true, ite_false, evalF_lit_any, Nat.cast_zero]
  exact ⟨hv.1, hv.2.1, hv.2.2.1, trivial⟩

#verify_clean arguments_value
#verify_clean Functions.apply_value
#verify_clean derive_call
#verify_clean Functions.apply_operation_value

end FormalRV.QParamSpecPPM.ResourceExpressions
