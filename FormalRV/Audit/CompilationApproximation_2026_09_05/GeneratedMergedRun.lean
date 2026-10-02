import FormalRV.QParamSpecPPM.ProductionConditions

/-! A merged run must be certified as one run. Two adjacent inverse S gates become one
Pauli frame in the actual compiler, consuming no preparation resources. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMergedRun

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft
open FormalRV.QParamSpecPPM.ProductionFrontend

def context : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], 6, 1, 5, .lit 1, .lit 2, .lit 5⟩

def sGate : Circ := .Rz (.lit 0) (.lit 1)
def source : Circ := .seq sGate sGate

noncomputable def generated : Generated context 2 ⟨.lit 0, []⟩ (.lit 0) source :=
  (build context 2 ⟨.lit 0, []⟩ (.lit 0) source).get (by rfl)

def single : ProductionCompile.At context (.lit 0) sGate :=
  (ProductionCompile.compileAt context (.lit 0) sGate).get (by rfl)

theorem conditions : generated.draft.conditions [] := by
  qppm_reduce_conditions
  norm_num

theorem retained_pending_run : generated.stage.pending.rots.length = 2 := rfl

theorem compact_resources :
    generated.stage.next.eval [] [] = 0 ∧ single.next.eval [] [] = 1 := by decide

theorem exact_error : (generated.draft.bounds []).error = 0 := rfl

theorem correct : Circ.toQParamPPMAST source = some generated.stage.raw ∧
    ∃ S actual : BaseCom 6,
      PendingCompiler.SourceAt [] 2 [] 6 [] 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate [] 64 [] 6 (.lit 1) (.lit 2) (.lit 5)
        [] generated.stage.raw = some actual ∧
      ∃ J : DensityMat 6 → DensityMat 6,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 5 2 2) actual S J 0 :=
  generated.correct [] rfl [] conditions

#verify_clean generated
#verify_clean conditions
#verify_clean retained_pending_run
#verify_clean compact_resources
#verify_clean exact_error
#verify_clean correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMergedRun
