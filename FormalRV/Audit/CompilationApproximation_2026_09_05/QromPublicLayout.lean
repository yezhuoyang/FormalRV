import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalAccess
import FormalRV.QParamSpecPPM.ReservationContinuation

/-! Local public-output conditions for the existing compiler resource interface. These
prove address equations of the actual saved blocks, in addition to global uniqueness. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromPublicLayout

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open SSAReservation QromTargetSpine QromTargetParameters QromTargetOutput

theorem front_width (σ : List (String × GExpr)) (base : GExpr)
    (env : VarEnv) (ae : ArrEnv) : (width .c (prefixResult σ base).1).eval env ae = 0 := by
  qppm_kernel_rfl

theorem middle_width (σ : List (String × GExpr)) (base : GExpr)
    (env : VarEnv) (ae : ArrEnv) : (width .c (middleResult σ base).1).eval env ae = 0 := by
  qppm_kernel_rfl

theorem suffix_width (σ : List (String × GExpr)) (base : GExpr)
    (env : VarEnv) (ae : ArrEnv) : (width .c (suffixResult σ base).1).eval env ae = 1 := by
  qppm_kernel_rfl

theorem loop_width (p : Parameters) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    (width .c (leafOutput p base)).eval env ae = 0 := by
  qppm_expose_access_syntax
  simp [width, destination, CSite.subst, ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound,
    FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]

theorem front (σ : List (String × GExpr)) (base : GExpr) (env : VarEnv) (ae : ArrEnv)
    (start : Nat) : conditions .c env ae start (prefixResult σ base).1 := by
  qppm_expose_access_syntax
  simp [conditions, destination, CSite.subst]

theorem middle (σ : List (String × GExpr)) (base : GExpr) (env : VarEnv) (ae : ArrEnv)
    (start : Nat) : conditions .c env ae start (middleResult σ base).1 := by
  qppm_expose_access_syntax
  simp [conditions, destination, CSite.subst]

theorem suffix (p : Parameters) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    conditions .c env ae (p.cb.1.eval env ae + 2^p.depth.1.eval env ae - 2)
      (suffixResult p.sigma base).1 := by
  qppm_expose_access_syntax
  simp [conditions, destination, width, CSite.subst, FormalRV.Symbolic.NExpr.subst, Parameters.sigma,
    Parameters.args, ClosedQromData.lookup_target, nexpr_eval]

theorem loop (p : Parameters) (base : GExpr) (env : VarEnv) (ae : ArrEnv) (start : Nat) :
    conditions .c env ae start (leafOutput p base) := by
  qppm_expose_access_syntax
  simp [conditions, destination, width, CSite.subst, ToCirc.recordPitch,
    FormalRV.QParam.ExprBounds.upperBound,
    FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]

theorem node (d : Nat) (p : Parameters) (base n1 n2 : GExpr)
    (hn : p.depth.1.eval [] [] = d+1) (ctx : Context p.sigma base n1)
    (out1 out2 : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (h1 : (width .c out1).eval env ae = 2^d-1 ∧
      conditions .c env ae (p.high.cb.1.eval env ae) out1)
    (h2 : (width .c out2).eval env ae = 2^d-1 ∧
      conditions .c env ae (p.low.cb.1.eval env ae) out2) :
    (width .c (ctx.fill out1 out2 n2)).eval env ae = 2^(d+1)-1 ∧
      conditions .c env ae (p.cb.1.eval env ae) (ctx.fill out1 out2 n2) := by
  have hp : 0 < 2^d := by positivity
  have hd := closedE_eval _ p.depth.2 env ae
  rw [hn] at hd
  have hl : p.low.cb.1.eval env ae = p.cb.1.eval env ae + (2^d-1) := by
    simp only [Parameters.low, Index.sub, Index.add, Index.pow, Index.lit, nexpr_eval, hd]
    simp only [Nat.add_sub_cancel]
    omega
  constructor
  · simp only [Context.fill, ReservationContinuation.width_plug, width, nexpr_eval,
      ← ctx.front_pin, ← ctx.middle_pin, front_width, middle_width, suffix_width,
      h1.1, h2.1, pow_succ]
    omega
  · simp only [Context.fill, ReservationContinuation.conditions_plug, conditions,
      ← ctx.front_pin, ← ctx.middle_pin, front_width, middle_width, h1.1, h2.1, Nat.add_zero]
    refine ⟨front _ _ _ _ _, h1.2, middle _ _ _ _ _, ?_, ?_⟩
    · simpa only [hl] using h2.2
    · convert suffix p n2 env ae using 1
      rw [hd, pow_succ]
      omega

#verify_clean front_width
#verify_clean middle_width
#verify_clean suffix_width
#verify_clean loop_width
#verify_clean front
#verify_clean middle
#verify_clean suffix
#verify_clean loop
#verify_clean node

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromPublicLayout
