import FormalRV.QParamSpecPPM.RecursiveResources.ResourceFunctionCalls

/-!
# Composition of resource-function proofs

This module composes resource-function proofs through arbitrarily many proved callees. Definition lookup
stays first-match, arguments keep the evaluator's binding semantics, and the required fuel increases at
each function boundary (`Functions.OperationDefinitions`, `Counts.StableValue`,
`Functions.apply_composed_value`, `Functions.apply_stable_value`, `Counts.stable_of_derived`). The
client must discharge each body proof; no numerical correctness oracle is added to a compiler
certificate.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceExpressions

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open FormalRV.QParamSpec.QParamSpec ResourceUsage

/-- The three definitions actually invoked by a resolved operation-count row. -/
def Functions.OperationDefinitions (f : Functions) (de : DefEnv) (c : Counts) : Prop :=
  de.find? (fun p ↦ p.1 == f.meas) = some (f.meas, { params := f.params, body := c.meas }) ∧
  de.find? (fun p ↦ p.1 == f.frame) = some (f.frame, { params := f.params, body := c.frame }) ∧
  de.find? (fun p ↦ p.1 == f.magicT) = some (f.magicT, { params := f.params, body := c.magicT })

/-- The bound is a minimum, not an exact evaluator fuel chosen to hide a deeper call. -/
def Counts.StableValue (c : Counts) (de : DefEnv) (depth : Nat) (context : Ctx)
    (cost : Cost) : Prop := ∀ fuel, depth ≤ fuel → c.Value de fuel context cost

/-- Encapsulate a proved body, including a body with further resource-function applications.
The actual saved expression arguments are bound exactly as in `SExpr.evalF`. -/
theorem Functions.apply_composed_value (f : Functions) (de : DefEnv) (c : Counts)
    (definitions : f.OperationDefinitions de c) (noSynthesis : f.synthesis = false)
    (args : List SExpr) (arity : f.params.length = args.length)
    (fuel : Nat) (context : Ctx) (cost : Cost)
    (body : c.Value de fuel
      { context with vars := f.params.zip (args.map (SExpr.evalF de fuel context)) ++
          context.vars } cost) :
    (f.apply args).Value de (fuel+1) context cost := by
  unfold Functions.apply Counts.Value
  rw [evalF_app_any _ _ _ _ _ _ _ definitions.1,
    evalF_app_any _ _ _ _ _ _ _ definitions.2.1,
    evalF_app_any _ _ _ _ _ _ _ definitions.2.2]
  simp only [noSynthesis, Bool.false_eq_true, ite_false, evalF_lit_any, Nat.cast_zero]
  exact ⟨body.1, body.2.1, body.2.2.1, trivial⟩

/-- A recursive body certificate with sufficient fuel gives a caller certificate with one
additional unit. Natural argument evaluation is independent of specification-function fuel. -/
theorem Functions.apply_stable_value (f : Functions) (de : DefEnv) (c : Counts)
    (definitions : f.OperationDefinitions de c) (noSynthesis : f.synthesis = false)
    (args : List GExpr) (translated : List SExpr)
    (emitted : args.mapM index = .ok translated) (arity : f.params.length = args.length)
    (env : VarEnv) (ae : ArrEnv) (context : Ctx)
    (ha : ∀ a ∈ args, IndexInputs env ae context a) (depth : Nat) (cost : Cost)
    (body : c.StableValue de depth (bindArguments f.params args env ae context) cost) :
    (f.apply translated).StableValue de (depth+1) context cost := by
  intro fuel enough
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hlen : translated.length = args.length := by
      have h := arguments_value args translated emitted de fuel env ae context ha
      have hl := congrArg List.length h
      simpa using! hl
    apply f.apply_composed_value de c definitions noSynthesis translated
      (arity.trans hlen.symm) fuel context cost
    rw [arguments_value args translated emitted de fuel env ae context ha]
    exact body fuel (by omega)

/-- The resolved-body proof is the base case of the same recursive fuel interface. -/
theorem Counts.stable_of_derived (p : QParamPPMAST) (c : Counts)
    (generated : derive [] none p = .ok c) (de : DefEnv)
    (env : VarEnv) (ae : ArrEnv) (context : Ctx)
    (hc : ResourceInputs env ae context p) :
    supported p = true ∧ c.StableValue de 0 context (reserved env ae p) := by
  refine ⟨(derive_value_local p c generated de 0 env ae context hc).1, ?_⟩
  intro fuel _
  exact (derive_value_local p c generated de fuel env ae context hc).2

theorem Counts.StableValue.add {a b : Counts} {de : DefEnv} {da db : Nat} {context : Ctx}
    {x y : Cost} (ha : a.StableValue de da context x) (hb : b.StableValue de db context y) :
    (a.add b).StableValue de (max da db) context (x.add y) := by
  intro fuel hf
  exact (ha fuel ((Nat.le_max_left _ _).trans hf)).add
    (hb fuel ((Nat.le_max_right _ _).trans hf))

/-- Loop iterations do not consume function fuel. Body certificates quantify all prefix
binder values because the existing emitter subtracts two prefix sums. -/
theorem Counts.StableValue.interval (de : DefEnv) (depth : Nat) (context : Ctx)
    (v : String) (lo hi : SExpr) (c : Counts) (l h : Nat) (g : Nat → Cost)
    (hl : ∀ fuel, depth ≤ fuel → SExpr.evalF de fuel context lo = (l : ℂ))
    (hh : ∀ fuel, depth ≤ fuel → SExpr.evalF de fuel context hi = (h : ℂ))
    (hb : ∀ k : Nat, c.StableValue de depth (context.withVar v (k : ℂ)) (g k)) :
    (c.interval v lo hi).StableValue de depth context
      (Cost.sum ((List.range (h-l)).map (fun k ↦ g (l+k)))) := by
  intro fuel hf
  exact Counts.Value.interval v lo hi c l h g (hl fuel hf) (hh fuel hf)
    (fun k ↦ hb k fuel hf)

/-- Fuel zero returns zero for function applications, regardless of their actual definitions.
This is evaluator behavior, not an admission theorem for a program that consumes resources. -/
theorem Functions.zero_fuel_value (f : Functions) (de : DefEnv) (context : Ctx)
    (args : List SExpr) : (f.apply args).Value de 0 context ({} : Cost) := by
  unfold Functions.apply Counts.Value
  split <;> simp [SExpr.evalF]

#verify_clean Functions.apply_composed_value
#verify_clean Functions.apply_stable_value
#verify_clean Counts.stable_of_derived
#verify_clean Counts.StableValue.add
#verify_clean Counts.StableValue.interval
#verify_clean Functions.zero_fuel_value

end FormalRV.QParamSpecPPM.ResourceExpressions
