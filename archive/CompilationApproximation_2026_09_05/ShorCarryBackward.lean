import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledCarry
import FormalRV.QParamSpecPPM.CitedBackwardFrontend

/-! Carry leaves with the stronger preservation certificate needed by descending callers.
The existing backward producer supplies preservation; ordinary forward bounds are not used
to infer it. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryBackward

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionConditions
open ShorLocalCallees (context)
open ShorControlledCarry (Kind source target parameters)

noncomputable def draft (kind : Kind) (dim D R M : Nat) :
    CitedBackwardDraft.Draft (context dim D R M) 16 128
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) (source kind) (target kind) :=
  (CitedBackwardFrontend.build (context dim D R M)
    (CitedBackwardFrontend.localBodies (context dim D R M))
    (CitedBackwardFrontend.catalog (context dim D R M) []) 16 128
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) (source kind) (target kind)).get
      (by cases kind <;> qppm_kernel_rfl)

theorem conditions (kind : Kind) (dim D R M a b carry control scratch : Nat)
    (ha : a < D) (hb : b < D) (hc : carry < D) (hctrl : control < D) (hs : scratch < D)
    (hab : a ≠ b) (hac : a ≠ carry) (hbc : b ≠ carry)
    (hca : control ≠ a) (hcb : control ≠ b) (hcc : control ≠ carry)
    (hsa : scratch ≠ a) (hsb : scratch ≠ b) (hsc : scratch ≠ carry)
    (hcs : control ≠ scratch)
    (hanc : D + 103 ≤ R) (hrec : R + 309 ≤ M) (hfit : M < dim) :
    (draft kind dim D R M).conditions (parameters a b carry control scratch) := by
  cases kind <;>
    qppm_discharge_conditions [context, parameters, ShorControlledCarry.args, GExpr.subst,
      FormalRV.Descent.CtrlGadget.ctlCwParam, FormalRV.Descent.CtrlGadget.ctlAncParam]

theorem error_zero (kind : Kind) (dim D R M : Nat) (env : VarEnv) :
    ((draft kind dim D R M).bounds env).error = 0 :=
  (draft kind dim D R M).error_zero (by cases kind <;> qppm_kernel_rfl) env

noncomputable def generated (kind : Kind) (dim D R M : Nat) :
    CitedBackwardDraft.Generated (context dim D R M) ShorCompileStages.rawGs 16
      (source kind) where
  compiled := (CitedCompile.compile Synthesis.truncate (source kind)).get
    (by cases kind <;> qppm_kernel_rfl)
  library := (ShorLocalCallees.hadamardGenerated dim D R M).library
  draft := draft kind dim D R M

theorem certificate (kind : Kind) (dim D R M a b carry control scratch : Nat)
    (ha : a < D) (hb : b < D) (hc : carry < D) (hctrl : control < D) (hs : scratch < D)
    (hab : a ≠ b) (hac : a ≠ carry) (hbc : b ≠ carry)
    (hca : control ≠ a) (hcb : control ≠ b) (hcc : control ≠ carry)
    (hsa : scratch ≠ a) (hsb : scratch ≠ b) (hsc : scratch ≠ carry)
    (hcs : control ≠ scratch)
    (hanc : D + 103 ≤ R) (hrec : R + 309 ≤ M) (hfit : M < dim) :
    ∃ P S : FormalRV.Framework.BaseCom dim,
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        CitedBackwardPacket.Packet (context dim D R M).gs (context dim D R M).pgs 16 128
          ((context dim D R M).cfgAt (.lit 0))
          ⟨.lit 0, []⟩ (draft kind dim D R M).after
          ⟨.lit 0, []⟩ (draft kind dim D R M).records [] dim
          (parameters a b carry control scratch) 0 D R M
          ((draft kind dim D R M).lo (parameters a b carry control scratch))
          ((draft kind dim D R M).hi (parameters a b carry control scratch))
          (source kind) (target kind) P S J
          ((draft kind dim D R M).bounds (parameters a b carry control scratch)) :=
  (draft kind dim D R M).produced (parameters a b carry control scratch)
    (conditions kind dim D R M a b carry control scratch ha hb hc hctrl hs
      hab hac hbc hca hcb hcc hsa hsb hsc hcs hanc hrec hfit)

#verify_clean draft
#verify_clean conditions
#verify_clean error_zero
#verify_clean generated
#verify_clean certificate

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryBackward
