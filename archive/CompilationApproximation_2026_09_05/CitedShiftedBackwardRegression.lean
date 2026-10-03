import FormalRV.QParamSpecPPM.CitedBackwardLocal
import FormalRV.QParamSpecPPM.CitedDraftInterop
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.KernelSyntax

/-! An allocating backward run at a symbolic data offset, composed into the actual embedded
compiler output. Resource preservation comes from the shared run producer. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedShiftedBackwardRegression

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.CitedCallSemantics

def context : ProductionDraft.Context :=
  ⟨[], [], [], Synthesis.truncate, 65, [], 64, 8, 60, .lit 8, .lit 20, .lit 60⟩

def child : Circ := .H (.lit 0)
def source : Circ := .embed (.var "shift") child

def compiled : CitedCompile.At Synthesis.truncate source :=
  (CitedCompile.compile Synthesis.truncate source).get (by qppm_kernel_rfl)

def childTarget : QParamPPMAST :=
  (match compiled.resolved with
    | .embed _ body => some body
    | _ => none).get (by qppm_kernel_rfl)

def scopedChild (site : GExpr) : QParamPPMAST × GExpr × ScopedCalls.AMap :=
  (ScopedCalls.inlineAt [] 64 site [] childTarget).get (by qppm_kernel_rfl)

noncomputable def backwardAt (site records off : GExpr) :
    CitedBackwardDraft.Draft context 2 64 ⟨site, []⟩ ⟨records, []⟩ off child childTarget :=
  CitedBackwardDraft.runAt context 2 64 ⟨site, []⟩
    ⟨(scopedChild site).2.1, (scopedChild site).2.2⟩ ⟨records, []⟩ off site child childTarget
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem admittedAt (site records off : GExpr) (env : VarEnv)
    (hdata : off.eval env [] < 8) (hanc : 8 + site.eval env [] + 3 ≤ 20)
    (hrec : 20 + records.eval env [] + 9 ≤ 60) :
    (backwardAt site records off).conditions env := by
  qppm_discharge_conditions [context, GExpr.subst]

noncomputable def backward : CitedBackwardDraft.Draft context 2 64
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.add (.lit 0) (.var "shift")) child childTarget :=
  (CitedBackwardLocal.build context 2 64 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩
    (.add (.lit 0) (.var "shift")) child childTarget).get (by qppm_kernel_rfl)

theorem backward_eq : backward =
    backwardAt (.lit 0) (.lit 0) (.add (.lit 0) (.var "shift")) := by qppm_kernel_rfl

theorem wrong_target_refused :
    (CitedBackwardLocal.build context 2 64 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩
      (.var "shift") child .nop).isSome = false := by qppm_kernel_rfl

def target : QParamPPMAST := .embed (.var "shift") childTarget

noncomputable def draft : CitedCallDraft.Draft context 3 65
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  CitedCallDraft.embed (.var "shift") (CitedCallDraft.ofBackward backward)

def parameters (shift : Nat) : VarEnv := [("shift", shift)]

theorem conditions (shift : Nat) (h : shift < 8) : draft.conditions (parameters shift) := by
  qppm_discharge_conditions [context, parameters, GExpr.subst]

theorem resources : backward.lo [] = 20 ∧ backward.hi [] = 29 := by
  constructor <;> qppm_kernel_rfl

noncomputable def generated : CitedCallDraft.Generated context [] 3 source where
  compiled := compiled
  library := by qppm_kernel_rfl
  draft := draft

theorem compiler_correct (shift : Nat) (h : shift < 8) : ∃ S actual : BaseCom 64,
    PendingCompiler.SourceAt [] 3 [] 64 (parameters shift) 0 source S ∧
    ScopedInterpretation.denote Synthesis.truncate [] 65 [] 64
      (.lit 8) (.lit 20) (.lit 60) (parameters shift) generated.compiled.raw = some actual ∧
    ∃ J : DensityMat 64 → DensityMat 64,
      Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 60 20 29) actual S J 0 := by
  simpa only [draft, CitedCallDraft.embed, CitedCallDraft.ofBackward,
    backward_eq, backwardAt, CitedBackwardDraft.runAt, ProductionDraft.run,
    ScopedProductionCore.runBounds,
    ScopedRunIntervals.recordStart, ProductionDraft.Context.cfgAt, context, nexpr_eval,
    Nat.add_zero] using (generated.correct (parameters shift) (conditions shift h)).2

#verify_clean backwardAt
#verify_clean admittedAt
#verify_clean backward
#verify_clean backward_eq
#verify_clean wrong_target_refused
#verify_clean draft
#verify_clean conditions
#verify_clean resources
#verify_clean generated
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedShiftedBackwardRegression
