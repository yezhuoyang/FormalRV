import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalCallees

/-! Compilation of the actual controlled swap leaf used by Shor's modular hierarchy. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledSwap

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionConditions
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

def source : Circ :=
  .call "!ctl!qubitSwap" [.var "a", .var "b", .var "__cw", .var "__anc"] MapExpr.idM

def target : QParamPPMAST :=
  .call "!ctl!qubitSwap" [.var "a", .var "b", .var "__cw", .var "__anc"] MapExpr.idM

noncomputable def draft (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 16 128
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  (CitedCallFrontend.build (context dim D R M)
    (CitedCallFrontend.localBodies (context dim D R M)) 16 128
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target).get (by qppm_kernel_rfl)

def parameters (a b control : Nat) : VarEnv :=
  [("a", a), ("b", b), ("__cw", control), ("__anc", 0)]

theorem ancilla_count (dim D R M : Nat) : (draft dim D R M).after.next = .lit 61 := by
  qppm_kernel_rfl

theorem record_count (dim D R M : Nat) (env : VarEnv) :
    (draft dim D R M).records.base.eval env [] = 183 := by
  qppm_kernel_rfl

theorem conditions (dim D R M a b control : Nat)
    (ha : a < D) (hb : b < D) (hc : control < D)
    (hab : a ≠ b) (hca : control ≠ a) (hcb : control ≠ b)
    (hanc : D + 61 ≤ R) (hrec : R + 183 ≤ M) (hfit : M < dim) :
    (draft dim D R M).conditions (parameters a b control) := by
  qppm_discharge_conditions [context, parameters, GExpr.subst,
    FormalRV.Descent.CtrlGadget.ctlCwParam, FormalRV.Descent.CtrlGadget.ctlAncParam]

theorem error_zero (dim D R M : Nat) (env : VarEnv) :
    ((draft dim D R M).bounds env).error = 0 :=
  (draft dim D R M).error_zero (by qppm_kernel_rfl) env

noncomputable def generated (dim D R M : Nat) :
    CitedCallDraft.Generated (context dim D R M) ShorCompileStages.rawGs 16 source where
  compiled := (CitedCompile.compile Synthesis.truncate source).get (by qppm_kernel_rfl)
  library := (ShorLocalCallees.hadamardGenerated dim D R M).library
  draft := draft dim D R M

theorem compiler_correct (dim D R M a b control : Nat)
    (ha : a < D) (hb : b < D) (hc : control < D)
    (hab : a ≠ b) (hca : control ≠ a) (hcb : control ≠ b)
    (hanc : D + 61 ≤ R) (hrec : R + 183 ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 16 [] dim (parameters a b control) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters a b control)
        (generated dim D R M).compiled.raw = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M ((draft dim D R M).lo (parameters a b control))
            ((draft dim D R M).hi (parameters a b control))) actual S J 0 := by
  have h := (generated dim D R M).correct (parameters a b control)
    (conditions dim D R M a b control ha hb hc hab hca hcb hanc hrec hfit)
  simpa only [generated, error_zero] using h.2

#verify_clean draft
#verify_clean ancilla_count
#verify_clean record_count
#verify_clean conditions
#verify_clean error_zero
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledSwap
