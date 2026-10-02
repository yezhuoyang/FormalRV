import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedMixedRuns

/-! A trailing barrier leaves the actual compiler target left-associated, while source
regrouping produces right-associated regions. The generated target-association proof connects
these through the real allocator. It cannot change retained records or normalize loop bodies. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedTargetAssociation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionFrontend
open GeneratedMixedRuns (middle measurement context)

def source : Circ := .seq middle (measurement "r2")
def environment (q r0 r1 r2 : Nat) : VarEnv :=
  [("q", q), ("r0", r0), ("r1", r1), ("r2", r2)]

noncomputable def generated (dim D : Nat) :
    Generated (context dim D) 12 ⟨.lit 0, []⟩ (.lit 0) source :=
  (build (context dim D) 12 ⟨.lit 0, []⟩ (.lit 0) source).get (by rfl)

theorem conditions (dim D q r0 r1 r2 : Nat)
    (hq : q < D) (hr0 : r0 < D) (hr1 : r1 < D) (hr2 : r2 < D) (hfit : D < dim) :
    (generated dim D).draft.conditions (environment q r0 r1 r2) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [environment, nexpr_eval] at * <;> omega)
    | (qppm_and_true
       all_goals (qppm_decide_true; change (0+q).succ ≤ D; omega))

theorem correct (dim D q r0 r1 r2 : Nat)
    (hq : q < D) (hr0 : r0 < D) (hr1 : r1 < D) (hr2 : r2 < D) (hfit : D < dim) :
    Circ.toQParamPPMAST source = some (generated dim D).stage.raw ∧
      ∃ S actual : BaseCom dim,
        PendingCompiler.SourceAt [] 12 [] dim (environment q r0 r1 r2) 0 source S ∧
        ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D)
          (.lit D) (environment q r0 r1 r2) (generated dim D).stage.raw = some actual ∧
        ∃ J : DensityMat dim → DensityMat dim,
          Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J 0 := by
  have h := (generated dim D).correct [] rfl (environment q r0 r1 r2)
    (conditions dim D q r0 r1 r2 hq hr0 hr1 hr2 hfit)
  rw [(generated dim D).draft.error_zero rfl] at h
  exact h

theorem actual_target_needs_association (dim D : Nat) :
    ((AllocatedAssociation.normalize (generated dim D).stage.out).out ==
      (generated dim D).stage.out) = false := rfl

theorem changed_record_rejected :
    (AllocatedAssociation.relate (.app .nop (.meas (.lit 0) (.lit 1)))
      (.meas (.lit 0) (.lit 2))).isSome = false := rfl

theorem loop_body_change_rejected :
    (AllocatedAssociation.relate
      (.forRange "i" (.lit 0) (.var "n") (.meas (.var "i") (.var "i")))
      (.forRange "i" (.lit 0) (.var "n") (.meas (.lit 0) (.var "i")))).isSome = false := rfl

theorem nonvacuous : (generated 5 4).draft.conditions (environment 0 1 2 3) :=
  conditions 5 4 0 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)

#verify_clean generated
#verify_clean conditions
#verify_clean correct
#verify_clean actual_target_needs_association
#verify_clean changed_record_rejected
#verify_clean loop_body_change_rejected
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedTargetAssociation
