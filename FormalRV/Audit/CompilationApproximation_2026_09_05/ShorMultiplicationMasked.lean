import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceProvider

/-! The masked-preparation leaf reached by the actual multiplication-loop operands. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationMasked

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorMaskedInstance
open ShorLocalCallees (context)

def operands : Operands :=
  ⟨.var "bits", .lit 2,
    .mod (.mul (.var "a") (.pow (.lit 2) (.var "w"))) (.var "N"),
    .add (.add (.lit 2) (.add (.mul (.lit 2) (.var "bits")) (.lit 1))) (.var "w"),
    .var "__cw", .var "__anc"⟩

theorem operand_hygiene : Hygiene operands := by
  simp [Hygiene, args, operands, FormalRV.Symbolic.NExpr.freeVars]

theorem actual_preparation_pin :
    ShorModAdd.prepSource.substE
      (ShorModAdd.caller.params.zip ShorMultiplication.addArgs) =
        .call "!ctl!prepMasked" (args operands) MapExpr.idM := by
  qppm_kernel_rfl

def parameters (bits N a control scratch w offset site record : Nat) : VarEnv :=
  [("bits", bits), ("N", N), ("a", a), ("__cw", control), ("__anc", scratch), ("w", w),
    ("offset", offset), ("site", site), ("record", record)]

noncomputable def draft (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 26 136
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      (.call "!ctl!prepMasked" (args operands) MapExpr.idM)
      (.call "!ctl!prepMasked" (args operands) MapExpr.idM) :=
  called (standard 23 cmap) operands dim D R M (.var "offset") (.var "site") (.var "record")
    (by qppm_kernel_rfl) operand_hygiene (by decide)

theorem conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits)
    (hdata : offset + 3 * bits + 3 ≤ D) (hc : offset + control < D)
    (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hanc : D + site + 21 * bits ≤ R)
    (hrec : R + record + 63 * bits ≤ M) (hfit : M < dim) :
    (draft dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  qppm_prepare_closed [context, parameters, operands, args, cell, ShorMaskedInstance.guard,
    GExpr.subst, ScopedRunAllocation.empty_preparations]
  all_goals intros
  all_goals simp [context, parameters, operands, args, cell, ShorMaskedInstance.guard, nexpr_eval,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart,
    ScopedRunIntervals.ancStart] at *
  all_goals omega

theorem error_zero (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    ((draft dim D R M cmap).bounds env).error = 0 :=
  (draft dim D R M cmap).error_zero (by qppm_kernel_rfl) env

theorem frontend_selects (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketFrontend.build (context dim D R M)
      (provider (standard 23 cmap) operands dim D R M
        (.var "offset") (.var "site") (.var "record") (by qppm_kernel_rfl)) 26 136
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      (.call "!ctl!prepMasked" (args operands) MapExpr.idM)
      (.call "!ctl!prepMasked" (args operands) MapExpr.idM) =
        some (draft dim D R M cmap) :=
  ShorMaskedInstance.frontend_builds (standard 23 cmap) operands dim D R M
    (.var "offset") (.var "site") (.var "record") (by qppm_kernel_rfl)
    operand_hygiene (by decide)

#verify_clean operand_hygiene
#verify_clean actual_preparation_pin
#verify_clean draft
#verify_clean conditions
#verify_clean error_zero
#verify_clean frontend_selects

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationMasked
