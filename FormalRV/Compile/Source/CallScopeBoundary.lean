import FormalRV.Compile.Source.SourceScope
import FormalRV.QParamSpecSys.Materialize.Materialize

/-!
# Environment obligation at the source-to-system call boundary

This module states the environment obligation at the source/QEC to system call boundary. Source
interpretation inherits caller locals, while system materialization uses global bindings and explicit
actuals. These agree on a callee expression only when unpassed scalar reads cannot be captured: the
check `uncaptured` (sound by `uncaptured_sound`) gives `call_agreement` and `index_agreement`, and
`implicit_capture_counterexample` shows that dropping an inherited local is observably wrong without it.
`explicit_actual_agrees` shows that passing the dependency as an explicit argument restores agreement.
No statement here silently identifies the two calling conventions.
-/

namespace FormalRV.Compile.CallScopeBoundary
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

def uncaptured (implicitNames : List String) (locals : VarEnv) : Bool :=
  implicitNames.all fun name ↦ !(locals.map Prod.fst).contains name

theorem uncaptured_sound {names : List String} {locals : VarEnv}
    (accepted : uncaptured names locals = true) :
    ∀ name ∈ names, name ∉ locals.map Prod.fst := by
  simpa [uncaptured, List.all_eq_true] using! accepted

/-- A sufficient structural condition for dropping caller locals without changing visible scalars. -/
theorem call_agreement (names : List String) (actuals locals globals : VarEnv)
    (accepted : uncaptured names locals = true) :
    SourceScope.Agrees (actuals.map Prod.fst ++ names) (actuals ++ globals)
      (actuals ++ locals ++ globals) :=
  SourceScope.called names globals globals actuals locals (by intro name _; rfl)
    (uncaptured_sound accepted)

/-- Every index of a closed callee has the same value in both calling conventions. -/
theorem index_agreement (e : GExpr) (arrays : ArrEnv)
    (names : List String) (actuals locals globals : VarEnv)
    (accepted : uncaptured names locals = true)
    (closed : ∀ name ∈ e.freeVars [], name ∈ actuals.map Prod.fst ++ names) :
    e.eval (actuals ++ globals) arrays = e.eval (actuals ++ locals ++ globals) arrays := by
  apply SourceScope.eval_congr
  intro name member
  exact call_agreement names actuals locals globals accepted name (closed name member)

/-- Renaming or dropping an inherited local is observably wrong without that condition. -/
theorem implicit_capture_counterexample :
    let caller : Instrument.Context := { env := [("n", 1), ("n", 0)] }
    let callee : PPMGadget := { name := "leaf", params := [], body := .nop }
    (caller.called callee [] MapExpr.idM).index (.var "n") ≠
      QParamSpecSys.Materialize.envOf [("n", 0)] "n" := by
  decide +kernel

theorem captured_name_refused : uncaptured ["n"] [("n", 1)] = false := rfl

theorem unrelated_local_allowed : uncaptured ["n"] [("k", 1)] = true := rfl

/-- Making the dependency an explicit argument restores agreement, even with shadowing. -/
theorem explicit_actual_agrees (value : Nat) (locals globals : VarEnv) (arrays : ArrEnv) :
    GExpr.eval (("n", value) :: globals) arrays (.var "n") =
      GExpr.eval (("n", value) :: (locals ++ globals)) arrays (.var "n") := by
  rfl

#verify_clean uncaptured_sound
#verify_clean call_agreement
#verify_clean index_agreement
#verify_clean implicit_capture_counterexample
#verify_clean captured_name_refused
#verify_clean unrelated_local_allowed
#verify_clean explicit_actual_agrees
end FormalRV.Compile.CallScopeBoundary
