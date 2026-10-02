import FormalRV.QParamSpecPPM.CitedBackwardFrontend
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Reuse the existing allocating Hadamard producer as a backward-certified retained callee.
This exercises the local adapter; it does not introduce a new Hadamard correctness proof. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedBackwardLocalRegression

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM

def sourceGadget : GadgetDef := ⟨"h", ["q"], .H (.var "q"), ""⟩
def rawGadget : PPMGadget :=
  ⟨"h", ["q"], (Circ.toQParamPPMAST sourceGadget.body).get (by qppm_kernel_rfl)⟩
def rawGs : PPMGadgetEnv := [rawGadget]
def targetGs : PPMGadgetEnv :=
  (Synthesis.resolveGadgets Synthesis.truncate rawGs).get (by qppm_kernel_rfl)
def context : ProductionDraft.Context :=
  ⟨[sourceGadget], rawGs, targetGs, Synthesis.truncate, 64, [], 16, 2, 14,
    .lit 2, .lit 5, .lit 14⟩
def source : Circ := .call "h" [.lit 1] MapExpr.idM
def target : QParamPPMAST := .call "h" [.lit 1] MapExpr.idM

noncomputable def draft : CitedBackwardDraft.Draft context 2 64
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  (CitedBackwardFrontend.build context (CitedBackwardFrontend.localBodies context)
    (CitedBackwardFrontend.catalog context []) 2 64
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target).get (by qppm_kernel_rfl)

theorem conditions : draft.conditions [] := by
  qppm_discharge_conditions [context, GExpr.subst]

noncomputable def generated : CitedBackwardDraft.Generated context rawGs 2 source where
  compiled := (CitedCompile.compile Synthesis.truncate source).get (by qppm_kernel_rfl)
  library := by qppm_kernel_rfl
  draft := draft

theorem compiler_correct : ∃ S actual : BaseCom 16,
    PendingCompiler.SourceAt [sourceGadget] 2 [] 16 [] 0 source S ∧
    ScopedInterpretation.denote Synthesis.truncate rawGs 64 [] 16
      (.lit 2) (.lit 5) (.lit 14) [] generated.compiled.raw = some actual ∧
    ∃ J : DensityMat 16 → DensityMat 16,
      Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 14 (draft.lo []) (draft.hi []))
        actual S J (draft.bounds []).error :=
  (generated.correct [] conditions).2

theorem allocated_records : draft.lo [] = 5 ∧ draft.hi [] = 14 := by
  constructor <;> qppm_kernel_rfl

theorem exact_error : (draft.bounds []).error = 0 := by qppm_kernel_rfl

theorem no_call_fallback :
    (CitedBackwardLocal.build context 2 64 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩
      (.lit 0) source target).isSome = false := by qppm_kernel_rfl

#verify_clean draft
#verify_clean conditions
#verify_clean generated
#verify_clean compiler_correct
#verify_clean allocated_records
#verify_clean exact_error
#verify_clean no_call_fallback

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedBackwardLocalRegression
