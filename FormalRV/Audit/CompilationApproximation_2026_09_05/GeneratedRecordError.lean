import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedLoopH
import FormalRV.QParamSpecPPM.ClosedProductionRecordAdmission

/-! Joining automatic record admission must not erase synthesis error. This reuses the
existing symbolic retained-call regression; its source and compiler are unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRecordError

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM GeneratedLoopH

theorem inputs (dim n k : Nat) :
    ClosedProductionFrontend.RecordInputs (called dim) (parameters n k) 0 := by
  constructor
  · change AllocatorRecordLayout.check (.add (.lit 2) (.lit 0))
      (.forRangeH "i" (.lit 0) (.var "n") .nop) = true
    rfl
  · change SSAReservation.conditions .c (parameters n k) [] 0
      (.forRangeH "i" (.lit 0) (.var "n") .nop)
    simp [SSAReservation.conditions, SSAReservation.width, SSAReservation.destination,
      ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]
  · change (0 + (SSAReservation.width .c
      (.forRangeH "i" (.lit 0) (.var "n") .nop)).eval (parameters n k) []) ≤ 2
    simp [SSAReservation.width, SSAReservation.destination, ToCirc.recordPitch,
      FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]
  · change 2 + (ToCirc.mWidth
      (.forRangeH "i" (.lit 0) (.var "n") .nop)).eval (parameters n k) [] ≤ 2
    simp [ToCirc.mWidth, ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound,
      FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]

theorem correct_with_error_and_records (dim n k : Nat) (hfit : 2 < dim) :
    ∃ S actual : BaseCom dim, ∃ c : Circ,
      PendingCompiler.SourceAt [leaf] 4 [] dim (parameters n k) 0 source S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [rawLeaf] 64 [] dim
        (.lit 2) (.lit 2) (.lit 2) (parameters n k) target = some actual ∧
      c.toBaseCom [] dim (parameters n k) 0 = some actual ∧
      (CircuitRecordSSA.writes (parameters n k) [] c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes (parameters n k) [] c, r < 2) ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 2 2 2) actual S J
          ((n : ℝ) * RzTruncationPacket.error k) := by
  obtain ⟨S, actual, c, hs, hd, _, hc, hssa, hcap, J, hq⟩ :=
    (called dim).correct_with_records (parameters n k) (call_conditions dim n k hfit) 0
      (inputs dim n k)
  refine ⟨S, actual, c, hs, hd, hc, hssa, hcap, J, ?_⟩
  have hlo : (called dim).draft.lo (parameters n k) = 2 := rfl
  have hhi : (called dim).draft.hi (parameters n k) = 2 := by
    change 2+0*(n-0) = 2
    simp
  simpa only [call_error, hlo, hhi] using hq

#verify_clean inputs
#verify_clean correct_with_error_and_records

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRecordError
