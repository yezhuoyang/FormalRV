import FormalRV.QParamSpecSys.Parametric.ParametricCallAssembly

/-!
# Uniform per-invocation resource fields

A witnessed file can reuse the constant-field admission machinery when every reachable invocation
evaluates its named resource expressions to the same fields as the file witness. This module checks that
condition: `Uniform` is the relation, `check` decides it and `sound` proves it, with `hasCalls` and
`no_calls` for call-free bodies. Shadowed parameters are checked in the actual callee environment, and
call-free loop bodies are discharged structurally without enumerating their iterations. Nonuniform
families use `ParametricCallAssembly`; this is a checked specialization, not a new resource model.
-/
namespace FormalRV.QParamSpecSys.UniformCallSpecifications
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize ParametricCallAssembly
set_option autoImplicit false

def hasCalls : SysProg → Bool
  | .skip | .op _ => false
  | .call _ _ _ => true
  | .seq a b => hasCalls a || hasCalls b
  | .forRange _ _ _ _ body | .guard _ body => hasCalls body

/-- Exact local interpretation of every reachable named clause. -/
inductive Uniform (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × IdxExpr)) : Bindings → SysProg → Prop where
  | skip {locals} : Uniform gadgets globals fields locals .skip
  | op {locals op} : Uniform gadgets globals fields locals (.op op)
  | seq {locals a b} (left : Uniform gadgets globals fields locals a)
      (right : Uniform gadgets globals fields locals b) :
      Uniform gadgets globals fields locals (.seq a b)
  | guard {locals reads body} (child : Uniform gadgets globals fields locals body) :
      Uniform gadgets globals fields locals (.guard reads body)
  | loop {locals binder lo hi period body}
      (trips : ∀ j ∈ List.range (hi.eval (envOf (locals ++ globals)) -
        lo.eval (envOf (locals ++ globals))),
        Uniform gadgets globals fields
          ((binder, lo.eval (envOf (locals ++ globals)) + j) :: locals) body) :
      Uniform gadgets globals fields locals (.forRange binder lo hi period body)
  | call {locals name args time gadget}
      (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
      (exactFields : callFields (namedExpressions fields) globals locals name gadget args =
        ParametricResourceSpec.evaluate (envOf globals) (namedExpressions fields name))
      (child : Uniform gadgets globals fields
        (SourceCompletion.arguments globals locals gadget args) gadget.body) :
      Uniform gadgets globals fields locals (.call name args time)

theorem no_calls {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × IdxExpr)} {body : SysProg} (absent : hasCalls body = false)
    (locals : Bindings) : Uniform gadgets globals fields locals body := by
  induction body generalizing locals with
  | skip => exact .skip
  | op op => exact .op
  | call name args time => simp [hasCalls] at absent
  | seq a b left right =>
      simp only [hasCalls, Bool.or_eq_false_iff] at absent
      exact .seq (left absent.1 locals) (right absent.2 locals)
  | guard reads body child => exact .guard (child absent locals)
  | forRange binder lo hi period body child =>
      exact .loop (fun _ _ ↦ child absent _)

def check (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × IdxExpr)) : Nat → Bindings → SysProg → Bool
  | 0, _, _ => false
  | fuel + 1, locals, body =>
      if !hasCalls body then true else
      match body with
      | .skip | .op _ => true
      | .seq a b => check gadgets globals fields fuel locals a &&
          check gadgets globals fields fuel locals b
      | .guard _ child => check gadgets globals fields fuel locals child
      | .forRange binder lo hi _ child =>
          (List.range (hi.eval (envOf (locals ++ globals)) -
            lo.eval (envOf (locals ++ globals)))).all (fun j ↦
            check gadgets globals fields fuel
              ((binder, lo.eval (envOf (locals ++ globals)) + j) :: locals) child)
      | .call name args _ =>
          match gadgets.find? (fun g ↦ g.name == name) with
          | none => false
          | some gadget =>
              decide (callFields (namedExpressions fields) globals locals name gadget args =
                ParametricResourceSpec.evaluate (envOf globals) (namedExpressions fields name)) &&
              check gadgets globals fields fuel
                (SourceCompletion.arguments globals locals gadget args) gadget.body

theorem sound {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × IdxExpr)} {fuel : Nat} {locals : Bindings} {body : SysProg}
    (accepted : check gadgets globals fields fuel locals body = true) :
    Uniform gadgets globals fields locals body := by
  induction fuel generalizing locals body with
  | zero => simp [check] at accepted
  | succ fuel ih =>
      by_cases absent : hasCalls body = false
      · exact no_calls absent locals
      · simp only [check, show hasCalls body = true from Bool.eq_true_of_not_eq_false absent,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
        cases body with
        | skip => exact .skip
        | op op => exact .op
        | seq a b =>
            simp only [Bool.and_eq_true] at accepted
            exact .seq (ih accepted.1) (ih accepted.2)
        | guard reads child => exact .guard (ih accepted)
        | forRange binder lo hi period child =>
            exact .loop (fun j member ↦ ih ((List.all_eq_true.mp accepted) j member))
        | call name args time =>
            dsimp only at accepted
            split at accepted
            · contradiction
            next gadget found =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
              exact .call found accepted.1 (ih accepted.2)

#verify_clean no_calls
#verify_clean sound
end FormalRV.QParamSpecSys.UniformCallSpecifications
