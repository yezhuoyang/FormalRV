import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceProvider

/-! Both constant-preparation positions with the actual multiplication comparison operands. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConstant

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorConstantInstance
open ShorLocalCallees (context)

inductive Position where
  | prefix | suffix

def capacity (position : Position) (cmap : ToCirc.CMap) : Capacity :=
  match position with
  | .prefix => comparisonPrefix cmap
  | .suffix => comparisonTail cmap

def operands : Operands :=
  ⟨.var "bits", .lit 2, .sub (.pow (.lit 2) (.var "bits")) (.var "N"),
    .var "__cw", .var "__anc"⟩

theorem operand_hygiene : Hygiene operands := by
  simp [Hygiene, args, operands, FormalRV.Symbolic.NExpr.freeVars]

theorem actual_preparation_pin :
    ShorModCompare.prepSource.substE
      (ShorModAdd.caller.params.zip ShorMultiplication.addArgs) =
        .call "!ctl!prepConst" (args operands) MapExpr.idM := by
  qppm_kernel_rfl

def parameters (bits N control scratch offset site record : Nat) : VarEnv :=
  [("bits", bits), ("N", N), ("__cw", control), ("__anc", scratch),
    ("offset", offset), ("site", site), ("record", record)]

noncomputable def draft (position : Position) (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M)
      ((capacity position cmap).sf + 3) ((capacity position cmap).tf + 3)
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      (.call "!ctl!prepConst" (args operands) MapExpr.idM)
      (.call "!ctl!prepConst" (args operands) MapExpr.idM) := by
  cases position <;>
    exact called _ operands dim D R M (.var "offset") (.var "site") (.var "record")
      (by qppm_kernel_rfl) operand_hygiene (by decide)

theorem conditions (position : Position)
    (dim D R M bits N control scratch offset site record : Nat) (cmap : ToCirc.CMap)
    (hdata : offset + 2 * bits + 3 ≤ D) (hc : offset + control < D)
    (hcontrol : control < 2 ∨ 2 * bits + 2 < control)
    (hanc : D + site + 3 * bits ≤ R)
    (hrec : R + record + 9 * bits ≤ M) (hfit : M < dim) :
    (draft position dim D R M cmap).conditions
      (parameters bits N control scratch offset site record) := by
  cases position <;>
    qppm_prepare_closed [context, parameters, operands, args, cell,
      ShorConstantInstance.guard, GExpr.subst, ScopedRunAllocation.empty_preparations]
  all_goals intros
  all_goals simp [context, parameters, operands, args, cell, ShorConstantInstance.guard,
    nexpr_eval, ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart,
    ScopedRunIntervals.ancStart] at *
  all_goals omega

theorem error_zero (position : Position) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (env : VarEnv) : ((draft position dim D R M cmap).bounds env).error = 0 :=
  (draft position dim D R M cmap).error_zero (by cases position <;> qppm_kernel_rfl) env

theorem frontend_selects (position : Position) (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketFrontend.build (context dim D R M)
      (provider (capacity position cmap) operands dim D R M
        (.var "offset") (.var "site") (.var "record") (by qppm_kernel_rfl))
      ((capacity position cmap).sf + 3) ((capacity position cmap).tf + 3)
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      (.call "!ctl!prepConst" (args operands) MapExpr.idM)
      (.call "!ctl!prepConst" (args operands) MapExpr.idM) =
        some (draft position dim D R M cmap) := by
  cases position <;>
    exact ShorConstantInstance.frontend_builds _ operands dim D R M
      (.var "offset") (.var "site") (.var "record") (by qppm_kernel_rfl)
      operand_hygiene (by decide)

#verify_clean operand_hygiene
#verify_clean actual_preparation_pin
#verify_clean draft
#verify_clean conditions
#verify_clean error_zero
#verify_clean frontend_selects

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConstant
