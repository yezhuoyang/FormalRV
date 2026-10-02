import FormalRV.QParamSpecPPM.ProductionAssociatedArtifact
import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedTargetAssociation
import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMixedApproximation

/-! The saved-artifact association checker runs the real synthesis and scoping passes.
Both a retained-measurement example and a parametric nonzero-error example use the shared
endpoint. Added no-ops change allocated syntax, while errors and retained records are fixed. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedSavedAssociation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionFrontend
open GeneratedMixedRuns (context)

def saved (raw : QParamPPMAST) : QParamPPMAST := .app .nop raw

noncomputable def retained (dim D : Nat) :
    SavedAssociation (context dim D) (GeneratedTargetAssociation.generated dim D).stage.out
      [] (saved (GeneratedTargetAssociation.generated dim D).stage.raw) :=
  (checkSavedAssociation (context dim D) (GeneratedTargetAssociation.generated dim D).stage.out
    [] (saved (GeneratedTargetAssociation.generated dim D).stage.raw)).get (by rfl)

theorem retained_correct (dim D q r0 r1 r2 : Nat)
    (hq : q < D) (hr0 : r0 < D) (hr1 : r1 < D) (hr2 : r2 < D) (hfit : D < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 12 [] dim
        (GeneratedTargetAssociation.environment q r0 r1 r2) 0
        GeneratedTargetAssociation.source S ∧
      ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D)
        (.lit D) (GeneratedTargetAssociation.environment q r0 r1 r2)
        (saved (GeneratedTargetAssociation.generated dim D).stage.raw) = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J 0 := by
  have h := (GeneratedTargetAssociation.generated dim D).correct_associated_artifact [] []
    _ rfl (retained dim D) (GeneratedTargetAssociation.environment q r0 r1 r2)
    (GeneratedTargetAssociation.conditions dim D q r0 r1 r2 hq hr0 hr1 hr2 hfit)
  rw [(GeneratedTargetAssociation.generated dim D).draft.error_zero rfl] at h
  exact h

noncomputable def approximate (dim D : Nat) :
    SavedAssociation (context dim D) (GeneratedMixedApproximation.generated dim D).stage.out
      [] (saved (GeneratedMixedApproximation.generated dim D).stage.raw) :=
  (checkSavedAssociation (context dim D) (GeneratedMixedApproximation.generated dim D).stage.out
    [] (saved (GeneratedMixedApproximation.generated dim D).stage.raw)).get (by rfl)

theorem approximate_correct (dim D q k n : Nat) (hq : q < D) (hfit : D < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 8 [] dim (GeneratedMixedApproximation.environment q k n) 0
        GeneratedMixedApproximation.source S ∧
      ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D)
        (.lit D) (GeneratedMixedApproximation.environment q k n)
        (saved (GeneratedMixedApproximation.generated dim D).stage.raw) = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J
          (((List.range n).map (fun i ↦ RzTruncationPacket.error (k+i))).sum) := by
  have h := (GeneratedMixedApproximation.generated dim D).correct_associated_artifact [] []
    _ rfl (approximate dim D) (GeneratedMixedApproximation.environment q k n)
    (GeneratedMixedApproximation.conditions dim D q k n hq hfit)
  rw [GeneratedMixedApproximation.budget dim D q k n (hq.trans hfit)] at h
  rw [(GeneratedMixedApproximation.intervals dim D q k n).1,
    (GeneratedMixedApproximation.intervals dim D q k n).2] at h
  exact h

theorem allocation_differs (dim D : Nat) :
    (allocation (context dim D) [] (GeneratedTargetAssociation.generated dim D).stage.raw ==
      allocation (context dim D) []
        (saved (GeneratedTargetAssociation.generated dim D).stage.raw)) = false := rfl

theorem changed_record_rejected (dim D : Nat) :
    (checkSavedAssociation (context dim D) (.meas (.lit 0) (.lit 1)) []
      (.app .nop (.meas (.lit 0) (.lit 2)))).isSome = false := rfl

theorem failed_scoping_rejected (dim D : Nat) :
    (checkSavedAssociation (context dim D) .nop []
      (.call "missing" [] MapExpr.idM)).isSome = false := rfl

theorem nonzero_witness :
    (GeneratedMixedApproximation.generated 2 1).draft.conditions
        (GeneratedMixedApproximation.environment 0 7 2) ∧
      0 < ((GeneratedMixedApproximation.generated 2 1).draft.bounds
        (GeneratedMixedApproximation.environment 0 7 2)).error :=
  GeneratedMixedApproximation.nonzero_witness

#verify_clean retained
#verify_clean retained_correct
#verify_clean approximate
#verify_clean approximate_correct
#verify_clean allocation_differs
#verify_clean changed_record_rejected
#verify_clean failed_scoping_rejected
#verify_clean nonzero_witness

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedSavedAssociation
