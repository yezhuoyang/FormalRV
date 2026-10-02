import FormalRV.QParamSpecPPM.SourceScopedSubstitution

/-! Source-boundary regressions for loops and nested identity calls. The nested callee's
argument deliberately reads the loop index; only the outer actual argument must avoid
capture. These are source-substitution checks, not a complete target nested-call producer. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralCallSubstitution

open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceScopedSubstitution
open FormalRV.QParamSpecPPM.SourceCallSubstitution (literalize)

def leaf : GadgetDef := ⟨"leaf", ["q"], .H (.var "q"), ""⟩
def body : Circ := .forRange "i" (.lit 0) (.var "n")
  (.call "leaf" [.add (.var "q") (.var "i")] MapExpr.idM)
def substitution : List (String × GExpr) :=
  [("n", .add (.var "count") (.lit 1)), ("q", .add (.var "base") (.lit 2))]

theorem accepted : avoidsCheck substitution body = true ∧ forwardCalls [leaf] body = true :=
  ⟨by decide, by decide⟩

theorem nested_loop (ae : ArrEnv) (env : VarEnv) (fuel : Nat) (hf : 2 ≤ fuel) :
    elabAt [leaf] ae fuel env (body.substE substitution) =
      elabAt [leaf] ae fuel env (body.substE (literalize env ae substitution)) :=
  elab_literalize [leaf] ae body substitution (avoids_checked _ _ accepted.1)
    accepted.2 fuel hf env

theorem head_loop (ae : ArrEnv) (env : VarEnv) (fuel : Nat) (hf : 2 ≤ fuel) :
    elabAt [leaf] ae fuel env
      ((Circ.forRangeH "i" (.lit 0) (.var "n") (.H (.var "q"))).substE substitution) =
    elabAt [leaf] ae fuel env
      ((Circ.forRangeH "i" (.lit 0) (.var "n") (.H (.var "q"))).substE
        (literalize env ae substitution)) :=
  elab_literalize [leaf] ae (.forRangeH "i" (.lit 0) (.var "n") (.H (.var "q")))
    substitution (avoids_checked _ _ (by decide)) rfl fuel hf env

theorem descending_loop (ae : ArrEnv) (env : VarEnv) (fuel : Nat) (hf : 2 ≤ fuel) :
    elabAt [leaf] ae fuel env
      ((Circ.forRangeDown "i" (.var "n") (.H (.var "q"))).substE substitution) =
    elabAt [leaf] ae fuel env
      ((Circ.forRangeDown "i" (.var "n") (.H (.var "q"))).substE
        (literalize env ae substitution)) :=
  elab_literalize [leaf] ae (.forRangeDown "i" (.var "n") (.H (.var "q")))
    substitution (avoids_checked _ _ (by decide)) rfl fuel hf env

theorem capture_rejected : avoidsCheck [("q", .var "i")] body = false := by decide
theorem unresolved_rejected : forwardCalls [] body = false := by decide
theorem placed_rejected :
    forwardCalls [leaf] (.call "leaf" [.lit 0] (MapExpr.shift (.lit 1))) = false := by decide

#verify_clean accepted
#verify_clean nested_loop
#verify_clean head_loop
#verify_clean descending_loop
#verify_clean capture_rejected
#verify_clean unresolved_rejected
#verify_clean placed_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralCallSubstitution
