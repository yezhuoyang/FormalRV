import FormalRV.QParamSpecPPM.CitedCallFrontend
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.KernelSyntax

/-! A retained call loop is drafted through a certificate catalog. Both loop associations use
the same layout entry. Missing entries refuse the loop, including zero runtime trips. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedLoopFrontendRegression

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ProductionConditions

def sourceGadget : GadgetDef := ⟨"x", ["wire"], .X (.var "wire"), ""⟩
def targetGadget : PPMGadget := ⟨"x", ["wire"], .frameP [⟨.var "wire", .x, .q⟩]⟩
def context : ProductionDraft.Context :=
  ⟨[sourceGadget], [targetGadget], [targetGadget], Synthesis.truncate,
    3, [], 8, 5, 7, .lit 5, .lit 6, .lit 7⟩

def sourceBody : Circ := .call "x" [.var "i"] MapExpr.idM
def targetBody : QParamPPMAST := .call "x" [.var "i"] MapExpr.idM
def source : Circ := .forRange "i" (.lit 0) (.var "n") sourceBody
def target : QParamPPMAST := .forRange "i" (.lit 0) (.var "n") targetBody
def sourceH : Circ := .forRangeH "i" (.lit 0) (.var "n") sourceBody
def targetH : QParamPPMAST := .forRangeH "i" (.lit 0) (.var "n") targetBody

def bodySummary : CitedScopeSummary.Summary context.pgs 2 ⟨.lit 0, []⟩ targetBody :=
  CitedScopeSummary.Summary.call (pg := targetGadget) rfl rfl
    (CitedScopeSummary.Summary.local (out := .frameP [⟨.var "i", .x, .q⟩])
      (after := ⟨.lit 0, []⟩) rfl rfl)

def entry : CitedLoopDraft.Entry context where
  key := ⟨2, .lit 0, [], .lit 0, [], .lit 0, "i", .lit 0, .var "n", targetBody⟩
  certificate :=
    CitedAllocationSummary.loopLayout bodySummary (.lit 0) rfl rfl bodySummary rfl
      ⟨ToCirc.frameCirc context.ab (.lit 0) [⟨.var "i", .x, .q⟩],
        ⟨.add (.lit 0) (.mul (.sub (.var "i") (.lit 0)) (.lit 0)), []⟩, rfl⟩

noncomputable def draft :
    CitedCallDraft.Draft context 3 3 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  (CitedCallFrontend.buildWithLayouts context (CitedCallFrontend.localBodies context)
    (CitedLoopDraft.catalog context [entry]) 3 3 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩
    (.lit 0) source target).get (by qppm_kernel_rfl)

noncomputable def draftH :
    CitedCallDraft.Draft context 3 3 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) sourceH targetH :=
  (CitedCallFrontend.buildWithLayouts context (CitedCallFrontend.localBodies context)
    (CitedLoopDraft.catalog context [entry]) 3 3 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩
    (.lit 0) sourceH targetH).get (by qppm_kernel_rfl)

def parameters (n : Nat) : VarEnv := [("n", n)]

theorem conditions (n : Nat) (hn : n ≤ 5) : draft.conditions (parameters n) := by
  qppm_discharge_conditions [parameters, context, GExpr.subst]

theorem conditionsH (n : Nat) (hn : n ≤ 5) : draftH.conditions (parameters n) := by
  qppm_discharge_conditions [parameters, context, GExpr.subst]

theorem missing_layout_refused :
    (CitedCallFrontend.build context (CitedCallFrontend.localBodies context) 3 3
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target).isSome = false := by
  qppm_kernel_rfl

noncomputable def generated :
    CitedCallDraft.Generated context [targetGadget] 3 source where
  compiled := (CitedCompile.compile Synthesis.truncate source).get (by qppm_kernel_rfl)
  library := rfl
  draft := draft

noncomputable def generatedH :
    CitedCallDraft.Generated context [targetGadget] 3 sourceH where
  compiled := (CitedCompile.compile Synthesis.truncate sourceH).get (by qppm_kernel_rfl)
  library := rfl
  draft := draftH

theorem compiler_correct (n : Nat) (hn : n ≤ 5) :
    ∃ S actual : BaseCom 8,
      PendingCompiler.SourceAt [sourceGadget] 3 [] 8 (parameters n) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate [targetGadget] 3 [] 8
        (.lit 5) (.lit 6) (.lit 7) (parameters n) target = some actual ∧
      ∃ J : DensityMat 8 → DensityMat 8,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool 7 (draft.lo (parameters n)) (draft.hi (parameters n)))
          actual S J (draft.bounds (parameters n)).error :=
  (generated.correct (parameters n) (conditions n hn)).2

theorem compiler_correctH (n : Nat) (hn : n ≤ 5) :
    ∃ S actual : BaseCom 8,
      PendingCompiler.SourceAt [sourceGadget] 3 [] 8 (parameters n) 0 sourceH S ∧
      ScopedInterpretation.denote Synthesis.truncate [targetGadget] 3 [] 8
        (.lit 5) (.lit 6) (.lit 7) (parameters n) targetH = some actual ∧
      ∃ J : DensityMat 8 → DensityMat 8,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool 7 (draftH.lo (parameters n)) (draftH.hi (parameters n)))
          actual S J (draftH.bounds (parameters n)).error :=
  (generatedH.correct (parameters n) (conditionsH n hn)).2

#verify_clean entry
#verify_clean conditions
#verify_clean conditionsH
#verify_clean missing_layout_refused
#verify_clean generated
#verify_clean generatedH
#verify_clean compiler_correct
#verify_clean compiler_correctH

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedLoopFrontendRegression
