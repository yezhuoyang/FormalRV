import FormalRV.QParamSpecPPM.ClosedProductionSemantics
import FormalRV.QParamSpecPPM.ClosedProductionConditions

/-! Descending retained-call compilation preserves parametric nonzero approximation.
The test uses the automatic frontend and its actual source/target execution endpoints. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedLoopDown

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)

def leaf : GadgetDef := ⟨"phase", ["q", "k"], .Rz (.var "q") (.var "k"), ""⟩
def rawLeaf : PPMGadget :=
  ⟨leaf.name, leaf.params, (Circ.toQParamPPMAST leaf.body).getD .nop⟩
def resolved : PPMGadgetEnv := (Synthesis.resolveGadgets Synthesis.truncate [rawLeaf]).getD []

def callContext (dim : Nat) : Context :=
  ⟨[leaf], [rawLeaf], resolved, Synthesis.truncate, 64, [], dim, 2, 2,
    .lit 2, .lit 2, .lit 2⟩

def source : Circ := .forRangeDown "i" (.var "n")
  (.call "phase" [.lit 0, .var "k"] MapExpr.idM)
def target : QParamPPMAST := (Circ.toQParamPPMAST source).getD .nop
def parameters (n k : Nat) : VarEnv := [("n", n), ("k", k)]

noncomputable def called (dim : Nat) :
    ClosedProductionFrontend.Generated (callContext dim) 4 source [rawLeaf] target :=
  (ClosedProductionFrontend.build (callContext dim) 4 source [rawLeaf] target).get
    (by qppm_kernel_rfl)

theorem call_conditions (dim n k : Nat) (hfit : 2 < dim) :
    (called dim).draft.conditions (parameters n k) := by
  qppm_solve_closed [callContext, parameters, ScopedCheckedRunLoops.inside]

theorem call_error (dim n k : Nat) : ((called dim).draft.bounds (parameters n k)).error =
    (n : ℝ) * RzTruncationPacket.error k := by
  change (Bounds.down (fun _ ↦ ⟨RzTruncationPacket.error k, 1, 1, 1⟩) n).error = _
  simp [Bounds.down_constant]

theorem call_positive (dim n k : Nat) (hn : 0 < n) :
    0 < ((called dim).draft.bounds (parameters n k)).error := by
  rw [call_error]
  exact mul_pos (by exact_mod_cast hn) (RzTruncationPacket.error_pos k)

theorem call_correct (dim n k : Nat) (hfit : 2 < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [leaf] 4 [] dim (parameters n k) 0 source S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [rawLeaf] 64 [] dim
        (.lit 2) (.lit 2) (.lit 2) (parameters n k) target = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 2 2 2) actual S J
          ((n : ℝ) * RzTruncationPacket.error k) := by
  have h := ((called dim).correct (parameters n k) (call_conditions dim n k hfit)).2
  have hlo : (called dim).draft.lo (parameters n k) = 2 := rfl
  have hhi : (called dim).draft.hi (parameters n k) = 2 := rfl
  simpa only [call_error, hlo, hhi] using h


theorem wrong_bound_rejected (dim : Nat) :
    (ClosedProductionFrontend.buildDraft (callContext dim) 4 ⟨.lit 0, []⟩ (.lit 0) source
      (some (.forRangeDown "i" (.add (.var "n") (.lit 1))
        (.call "phase" [.lit 0, .var "k"] MapExpr.idM), .lit 0))).isSome = false :=
  by qppm_kernel_rfl

theorem wrong_direction_rejected (dim : Nat) :
    (ClosedProductionFrontend.buildDraft (callContext dim) 4 ⟨.lit 0, []⟩ (.lit 0) source
      (some (.forRange "i" (.lit 0) (.var "n")
        (.call "phase" [.lit 0, .var "k"] MapExpr.idM), .lit 0))).isSome = false :=
  by qppm_kernel_rfl

#verify_clean called
#verify_clean call_conditions
#verify_clean call_error
#verify_clean call_positive
#verify_clean call_correct
#verify_clean wrong_bound_rejected
#verify_clean wrong_direction_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedLoopDown
