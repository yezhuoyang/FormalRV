import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrepConditions

/-! Actual controlled preparation leaves, including their symbolic loops and parameter branches.
Control wires are explicitly separated from the addressed data interval. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrep

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionConditions
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

theorem error_zero (kind : Kind) (dim D R M : Nat) (env : VarEnv) :
    ((draft kind dim D R M).bounds env).error = 0 :=
  (draft kind dim D R M).error_zero (by cases kind <;> qppm_kernel_rfl) env

noncomputable def generated (kind : Kind) (dim D R M : Nat) :
    CitedCallDraft.Generated (context dim D R M) ShorCompileStages.rawGs 16 (source kind) where
  compiled := (CitedCompile.compile Synthesis.truncate (source kind)).get
    (by cases kind <;> qppm_kernel_rfl)
  library := (ShorLocalCallees.hadamardGenerated dim D R M).library
  draft := draft kind dim D R M

theorem compiler_correct (kind : Kind) (dim D R M bits base cst flag control : Nat)
    (hdata : base + 2 * bits + 1 ≤ D) (hf : flag < D) (hc : control < D)
    (hfc : flag ≠ control)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + pitch kind * bits ≤ R)
    (hrec : R + (3 * pitch kind) * bits ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 16 [] dim
        (parameters bits base cst flag control) 0 (source kind) S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters bits base cst flag control)
        (generated kind dim D R M).compiled.raw = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((draft kind dim D R M).lo (parameters bits base cst flag control))
            ((draft kind dim D R M).hi (parameters bits base cst flag control))) actual S J 0 := by
  have h := (generated kind dim D R M).correct (parameters bits base cst flag control)
    (conditions kind dim D R M bits base cst flag control hdata hf hc hfc hflag hcontrol
      hanc hrec hfit)
  simpa only [generated, error_zero] using h.2

#verify_clean error_zero
#verify_clean generated
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrep
