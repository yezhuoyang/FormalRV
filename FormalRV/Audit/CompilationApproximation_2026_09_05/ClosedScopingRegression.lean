import FormalRV.QParamPPM.ClosedBranchScoping
import FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveScopingRegression

/-! Selected parameter recursion terminates without selecting runtime records or exporting
private handles. These are kernel checks, including rejection controls for scope mistakes. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedScopingRegression

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open ClosedBranchScoping RecursiveScopingRegression

theorem former_counterexample_admitted (fuel : Nat) :
    ClosedBranchScoping.inlineCallsScoped gadgets (fuel+2) body =
      some (.ite guard .nop .nop, .lit 0) := rfl

theorem unknown_parameter_not_selected : decision (.isZero (.var "d")) = none := rfl
theorem array_not_selected : decision (.isZero (.idx "T" (.lit 0))) = none := rfl

def localFrame : QParamPPMAST := .frameP [⟨.lit 0, .z, .anc⟩]
def preparation : QParamPPMAST := .prepMagic .yState (.lit 0)

theorem unprepared_handle_refused :
    ClosedBranchScoping.inlineCallsScoped [] 4 localFrame = none := rfl

theorem selected_branch_handle_cannot_escape :
    ClosedBranchScoping.inlineCallsScoped [] 8
      (.app (.ite (.isZero (.lit 0)) preparation .nop) localFrame) = none := rfl

theorem measured_body_is_checked :
    ClosedBranchScoping.inlineCallsScoped [] 8 (.cond ⟨.lit 0, .c⟩ localFrame) = none := rfl

theorem wrong_arity_refused :
    ClosedBranchScoping.inlineCallsScoped gadgets 8 (.call "again" [.lit 0] MapExpr.idM) =
      none := rfl

theorem missing_call_refused :
    ClosedBranchScoping.inlineCallsScoped [] 8 (.call "absent" [] MapExpr.idM) = none := rfl

def prepareGadgets : PPMGadgetEnv := [⟨"prepare", [], preparation⟩]
def prepareCall : QParamPPMAST := .call "prepare" [] MapExpr.idM

theorem repeated_calls_allocate_fresh :
    ClosedBranchScoping.inlineCallsScoped prepareGadgets 8 (.app prepareCall prepareCall) =
      some (.app (.prepMagic .yState (.lit 0)) (.prepMagic .yState (.lit 1)), .lit 2) := rfl

#verify_clean former_counterexample_admitted
#verify_clean unknown_parameter_not_selected
#verify_clean array_not_selected
#verify_clean unprepared_handle_refused
#verify_clean selected_branch_handle_cannot_escape
#verify_clean measured_body_is_checked
#verify_clean wrong_arity_refused
#verify_clean missing_call_refused
#verify_clean repeated_calls_allocate_fresh

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedScopingRegression
