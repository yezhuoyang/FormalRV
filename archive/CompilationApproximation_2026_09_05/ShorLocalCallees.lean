import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompileStages
import FormalRV.QParamSpecPPM.ProductionFrontend
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.KernelSyntax
import FormalRV.QParamSpecPPM.CitedCallFrontend

/-! Local compilation certificates for Shor's declared callees with explicit resource bands.
The source definitions are read from the ctrl-eliminated gadget environment. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalCallees

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open FormalRV.QParamSpecPPM.ProductionConditions

def context (dim D R M : Nat) : ProductionDraft.Context :=
  ⟨shGadgetsCtl, ShorCompileStages.rawGs, ShorCompileStages.resolvedGs,
    Synthesis.truncate, 128, [], dim, D, M, .lit D, .lit R, .lit M⟩

def nparH : GadgetDef := (GadgetEnv.find shGadgetsCtl "nparH").get (by qppm_kernel_rfl)

theorem nparH_body :
    nparH.body = .forRange "i" (.lit 0) (.var "n") (.H (.add (.var "base") (.var "i"))) := by
  qppm_kernel_rfl

def parameters (n base : Nat) : VarEnv := [("n", n), ("base", base)]

noncomputable def hadamards (dim D R M : Nat) :
    ProductionFrontend.Generated (context dim D R M) 8 ⟨.lit 0, []⟩ (.lit 0) nparH.body :=
  (ProductionFrontend.build (context dim D R M) 8 ⟨.lit 0, []⟩ (.lit 0) nparH.body).get
    (by qppm_kernel_rfl)

theorem hadamard_conditions (dim D R M n base : Nat)
    (hdata : base + n ≤ D) (hanc : D + 3 * n ≤ R)
    (hrec : R + 9 * n ≤ M) (hfit : M < dim) :
    (hadamards dim D R M).draft.conditions (parameters n base) := by
  qppm_discharge_conditions [context, parameters]

def hadamardCall : Circ := .call "nparH" [.var "n", .var "base"] MapExpr.idM
def hadamardTarget : QParamPPMAST := .call "nparH" [.var "n", .var "base"] MapExpr.idM

noncomputable def calledHadamards (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 9 128 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      hadamardCall hadamardTarget :=
  (CitedCallFrontend.build (context dim D R M)
    (CitedCallFrontend.localBodies (context dim D R M)) 9 128
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) hadamardCall hadamardTarget).get
      (by qppm_kernel_rfl)

theorem called_hadamard_conditions (dim D R M n base : Nat)
    (hdata : base + n ≤ D) (hanc : D + 3 * n ≤ R)
    (hrec : R + 9 * n ≤ M) (hfit : M < dim) :
    (calledHadamards dim D R M).conditions (parameters n base) := by
  qppm_discharge_conditions [context, parameters, GExpr.subst]

def measurePhase : GadgetDef :=
  (GadgetEnv.find shGadgetsCtl "measurePhase").get (by qppm_kernel_rfl)

def readoutParameters (n base rec cb : Nat) : VarEnv :=
  [("n", n), ("base", base), ("rec", rec), ("cb", cb)]

def readoutCall : Circ :=
  .call "measurePhase" [.var "n", .var "base", .var "rec", .var "cb"] MapExpr.idM
def readoutTarget : QParamPPMAST :=
  .call "measurePhase" [.var "n", .var "base", .var "rec", .var "cb"] MapExpr.idM

noncomputable def calledReadout (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 9 128 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      readoutCall readoutTarget :=
  (CitedCallFrontend.build (context dim D R M)
    (CitedCallFrontend.localBodies (context dim D R M)) 9 128
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) readoutCall readoutTarget).get
      (by qppm_kernel_rfl)

theorem called_readout_conditions (dim D R M n base rec cb : Nat)
    (hdata : base + n ≤ rec) (hsep : rec + n ≤ cb) (hcb : cb + n ≤ D)
    (hanc : D ≤ R) (hrec : R ≤ M) (hfit : M < dim) :
    (calledReadout dim D R M).conditions (readoutParameters n base rec cb) := by
  qppm_discharge_conditions [context, readoutParameters, GExpr.subst]

noncomputable def hadamardGenerated (dim D R M : Nat) :
    CitedCallDraft.Generated (context dim D R M) ShorCompileStages.rawGs 9 hadamardCall where
  compiled := (CitedCompile.compile Synthesis.truncate hadamardCall).get (by qppm_kernel_rfl)
  library := by qppm_kernel_rfl
  draft := calledHadamards dim D R M

noncomputable def readoutGenerated (dim D R M : Nat) :
    CitedCallDraft.Generated (context dim D R M) ShorCompileStages.rawGs 9 readoutCall where
  compiled := (CitedCompile.compile Synthesis.truncate readoutCall).get (by qppm_kernel_rfl)
  library := by qppm_kernel_rfl
  draft := calledReadout dim D R M

set_option maxHeartbeats 800000 in
theorem hadamard_compiler_correct (dim D R M n base : Nat)
    (hdata : base + n ≤ D) (hanc : D + 3 * n ≤ R)
    (hrec : R + 9 * n ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 9 [] dim (parameters n base) 0 hadamardCall S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (parameters n base) hadamardTarget = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M ((calledHadamards dim D R M).lo (parameters n base))
            ((calledHadamards dim D R M).hi (parameters n base))) actual S J 0 := by
  obtain ⟨_, S, actual, hs, ht, J, hj⟩ := (hadamardGenerated dim D R M).correct
    (parameters n base) (called_hadamard_conditions dim D R M n base hdata hanc hrec hfit)
  refine ⟨S, actual, hs, ht, J, ?_⟩
  have hz := (calledHadamards dim D R M).error_zero (by qppm_kernel_rfl) (parameters n base)
  change Junk.ApproxLowersUpToJunkOn _ actual S J
    ((calledHadamards dim D R M).bounds (parameters n base)).error at hj
  rwa [hz] at hj

theorem readout_compiler_correct (dim D R M n base rec cb : Nat)
    (hdata : base + n ≤ rec) (hsep : rec + n ≤ cb) (hcb : cb + n ≤ D)
    (hanc : D ≤ R) (hrec : R ≤ M) (hfit : M < dim) :
    ∃ S actual : FormalRV.Framework.BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 9 [] dim
        (readoutParameters n base rec cb) 0 readoutCall S ∧
      ScopedInterpretation.denote Synthesis.truncate ShorCompileStages.rawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (readoutParameters n base rec cb) readoutTarget = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat dim → FormalRV.Framework.DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((calledReadout dim D R M).lo (readoutParameters n base rec cb))
            ((calledReadout dim D R M).hi (readoutParameters n base rec cb))) actual S J 0 := by
  obtain ⟨_, S, actual, hs, ht, J, hj⟩ := (readoutGenerated dim D R M).correct
    (readoutParameters n base rec cb)
    (called_readout_conditions dim D R M n base rec cb hdata hsep hcb hanc hrec hfit)
  refine ⟨S, actual, hs, ht, J, ?_⟩
  have hz := (calledReadout dim D R M).error_zero (by qppm_kernel_rfl)
    (readoutParameters n base rec cb)
  change Junk.ApproxLowersUpToJunkOn _ actual S J
    ((calledReadout dim D R M).bounds (readoutParameters n base rec cb)).error at hj
  rwa [hz] at hj

#verify_clean nparH_body
#verify_clean hadamard_conditions
#verify_clean called_hadamard_conditions
#verify_clean called_readout_conditions
#verify_clean hadamardGenerated
#verify_clean readoutGenerated
#verify_clean hadamard_compiler_correct
#verify_clean readout_compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalCallees
