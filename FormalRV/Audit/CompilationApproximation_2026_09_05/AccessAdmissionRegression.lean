import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRecordError
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalAccess
import FormalRV.QParamSpecPPM.ClosedProductionAccessAdmission
import FormalRV.QParamSpecPPM.SymbolicAccess

/-! Removing a real saved creation is rejected. Adding access admission to the compiler
endpoint preserves the existing symbolic, nonzero rotation-approximation allowance. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.AccessAdmissionRegression

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM GeneratedLoopH

def removedPreparation : QParamPPMAST :=
  match (QromTargetSpine.prefixResult [] (.lit 0)).1 with
  | .app _ tail => tail
  | p => p

def removeMeasurement : QParamPPMAST → QParamPPMAST
  | .app (.measP _ _) tail => tail
  | .app head tail => .app head (removeMeasurement tail)
  | p => p

theorem missing_preparation_rejected :
    ¬ AccessSummary.Verified removedPreparation [] [] := by
  unfold AccessSummary.Verified
  decide +kernel

theorem missing_measurement_rejected :
    ¬ AccessSummary.Verified
      (removeMeasurement (QromTargetSpine.prefixResult [] (.lit 0)).1) [] [] := by
  unfold AccessSummary.Verified
  decide +kernel

theorem access (dim n k : Nat) :
    AccessSummary.Verified (called dim).target.out (parameters n k) [] := by
  apply SymbolicAccess.check_sound
  qppm_kernel_rfl

theorem correct_with_error_and_access (dim n k : Nat) (hfit : 2 < dim) :
    ∃ S actual : BaseCom dim, ∃ c : Circ,
      PendingCompiler.SourceAt [leaf] 4 [] dim (parameters n k) 0 source S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [rawLeaf] 64 [] dim
        (.lit 2) (.lit 2) (.lit 2) (parameters n k) target = some actual ∧
      c.toBaseCom [] dim (parameters n k) 0 = some actual ∧
      (CircuitRecordSSA.writes (parameters n k) [] c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes (parameters n k) [] c, r < 2) ∧
      (∀ choose, AccessSummary.Safe []
        (AccessSummary.trace choose (parameters n k) [] (called dim).target.out)) ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 2 2 2) actual S J
          ((n : ℝ) * RzTruncationPacket.error k) := by
  obtain ⟨S, actual, c, hs, hd, _, hc, hssa, hcap, hsafe, J, hq⟩ :=
    (called dim).correct_with_access (parameters n k) (call_conditions dim n k hfit) 0
      (GeneratedRecordError.inputs dim n k) (access dim n k)
  refine ⟨S, actual, c, hs, hd, hc, hssa, hcap, hsafe, J, ?_⟩
  have hlo : (called dim).draft.lo (parameters n k) = 2 := rfl
  have hhi : (called dim).draft.hi (parameters n k) = 2 := by
    change 2+0*(n-0) = 2
    simp
  simpa only [call_error, hlo, hhi] using hq

#verify_clean missing_preparation_rejected
#verify_clean missing_measurement_rejected
#verify_clean access
#verify_clean correct_with_error_and_access

end FormalRV.Audit.CompilationApproximation_2026_09_05.AccessAdmissionRegression
