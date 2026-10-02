import FormalRV.QParamPPM.ToCirc

/-! Uniform record layouts retain their exact symbolic widths. These simplification
rules apply only after proving that the width does not mention the loop binder;
they do not simplify genuinely varying or unsupported bounds. -/

set_option autoImplicit false

namespace FormalRV.QParamPPM.ToCirc

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam.ExprBounds

/-- An independent record width is preserved verbatim by bounded allocation. -/
@[simp] theorem recordPitch_of_not_free (v : String) (hi width : GExpr)
    (h : v ∉ width.freeVars []) : recordPitch v hi width = width := by
  simp only [recordPitch, upperBound_of_not_free v hi width h, Option.getD_some]

/-- Every binder-independent record width satisfies the allocator's width guard. -/
@[simp] theorem recordLayoutOK_of_not_free (v : String) (hi : GExpr) (p : QParamPPMAST)
    (h : v ∉ (mWidth p).freeVars []) : recordLayoutOK v hi p = true := by
  simp only [recordLayoutOK, upperBound_of_not_free v hi (mWidth p) h]
  rfl

-- The simplifier can discharge independence structurally without evaluating
-- symbolic parameters or expanding the bound-construction algorithm.
example (hi : GExpr) :
    recordPitch "i" hi (.add (.mul (.var "n") (.lit 9)) (.lit 6)) =
      .add (.mul (.var "n") (.lit 9)) (.lit 6) := by
  simp [FormalRV.Symbolic.NExpr.freeVars]

example (v : String) (hi : GExpr) : recordLayoutOK v hi .nop = true := by
  simp [mWidth, FormalRV.Symbolic.NExpr.freeVars]

#verify_clean recordPitch_of_not_free
#verify_clean recordLayoutOK_of_not_free

end FormalRV.QParamPPM.ToCirc
