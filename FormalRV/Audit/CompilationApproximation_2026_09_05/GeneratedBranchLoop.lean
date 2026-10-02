import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.ProductionArtifact

/-! Parameter control and right-associated loops retain a symbolic nonzero compiler bound.
Both branches are checked, including an unexecuted malformed branch. No quantum oracle is
supplied by this client. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedBranchLoop

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionFrontend
open FormalRV.QParamSpecPPM.ScopedProductionCore

def context (dim : Nat) : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], dim, 2, 2, .lit 2, .lit 2, .lit 2⟩

def source : Circ :=
  .forRangeH "i" (.lit 0) (.var "n")
    (.ite (.isZero (.var "flag")) (.Rz (.lit 0) (.var "k"))
      .skip)

def env (n k flag : Nat) : VarEnv := [("n", n), ("k", k), ("flag", flag)]

noncomputable def generated (dim : Nat) :
    Generated (context dim) 3 ⟨.lit 0, []⟩ (.lit 0) source :=
  (build (context dim) 3 ⟨.lit 0, []⟩ (.lit 0) source).get (by rfl)

theorem conditions (dim n k flag : Nat) (hfit : 2 < dim) :
    (generated dim).draft.conditions (env n k flag) := by
  qppm_reduce_conditions
  simp [env, nexpr_eval, show 3 ≤ dim by omega]

theorem positive_branch_budget (dim n k : Nat) :
    ((generated dim).draft.bounds (env n k 0)).error =
      (n : ℝ) * RzTruncationPacket.error k := by
  change (Bounds.loop (fun i ↦ if GPred.eval (("i", 0+i) :: env n k 0) []
    (.isZero (.var "flag")) then ⟨RzTruncationPacket.error k, 1, 1, 1⟩
    else Bounds.exact) (n-0)).error = _
  simp [GPred.eval, nexpr_eval, env, Bounds.loop_constant]

theorem identity_branch_exact (dim n k flag : Nat) (hf : flag ≠ 0) :
    ((generated dim).draft.bounds (env n k flag)).error = 0 := by
  change (Bounds.loop (fun i ↦ if GPred.eval (("i", 0+i) :: env n k flag) []
    (.isZero (.var "flag")) then ⟨RzTruncationPacket.error k, 1, 1, 1⟩
    else Bounds.exact) (n-0)).error = _
  apply Bounds.loop_error_zero
  intro i
  simp [env, GPred.eval, nexpr_eval, hf, Bounds.exact]

theorem correct (dim n k : Nat) (hfit : 2 < dim) :
    Circ.toQParamPPMAST source = some (generated dim).stage.raw ∧
      ∃ S actual : BaseCom dim,
        PendingCompiler.SourceAt [] 3 [] dim (env n k 0) 0 source S ∧
        ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit 2) (.lit 2)
          (.lit 2) (env n k 0) (generated dim).stage.raw = some actual ∧
        ∃ J : DensityMat dim → DensityMat dim,
          Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 2 2 2) actual S J
            ((n : ℝ) * RzTruncationPacket.error k) := by
  have h := (generated dim).correct [] rfl (env n k 0) (conditions dim n k 0 hfit)
  have hlo : (generated dim).draft.lo (env n k 0) = 2 := rfl
  have hhi : (generated dim).draft.hi (env n k 0) = 2 := by
    change 2 + 0 * (n-0) = 2
    simp
  simpa only [positive_branch_budget, hlo, hhi] using h

theorem rejected_unexecuted_arm (dim : Nat) :
    (build (context dim) 3 ⟨.lit 0, []⟩ (.lit 0)
      (.ite (.isZero (.lit 0)) .skip (.call "missing" [] MapExpr.idM))).isSome = false := rfl

theorem wrong_record_rejected (dim : Nat) :
    allocation (context dim) [] (.meas (.lit 0) (.lit 1)) ≠
      allocation (context dim) [] (.meas (.lit 0) (.lit 0)) := by
  change some (Circ.measure (.add (.lit 0) (.lit 0)) (.lit 1)) ≠
    some (Circ.measure (.add (.lit 0) (.lit 0)) (.lit 0))
  decide

theorem nonvacuous : (generated 3).draft.conditions (env 2 7 0) :=
  conditions 3 2 7 0 (by omega)

#verify_clean generated
#verify_clean conditions
#verify_clean positive_branch_budget
#verify_clean identity_branch_exact
#verify_clean correct
#verify_clean rejected_unexecuted_arm
#verify_clean wrong_record_rejected
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedBranchLoop
