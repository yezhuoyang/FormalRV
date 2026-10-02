import FormalRV.QParamSpecPPM.GuardedProductionConditions

/-! Automatic branch construction with different retained guards and nonzero approximation
bounds. This regression tests a local compilation region; it is not a saved-file resource or
whole-program SSA certificate. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedBranchRegression

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.GuardedProductionFrontend

def context (dim : Nat) : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], dim, 4, 16, .lit 4, .lit 7, .lit 16⟩
def parameters (choice k : Nat) : VarEnv := [("choice", choice), ("k", k)]
def guard : GPred := .isZero (.var "choice")
def source : Circ := .ite guard
  (.cif (.lit 0) (.Rz (.lit 1) (.var "k")))
  (.cif (.lit 2) (.Rz (.lit 1) (.add (.var "k") (.lit 1))))
def target : QParamPPMAST := .ite guard (.cond ⟨.lit 0, .c⟩ .nop) (.cond ⟨.lit 2, .c⟩ .nop)

noncomputable def generated (dim : Nat) : Generated (context dim) 3 source [] target :=
  (build (context dim) 3 source [] target).get (by rfl)

theorem conditions (dim choice k : Nat) (hfit : 16 < dim) :
    (generated dim).draft.conditions (parameters choice k) := by
  qppm_solve_guarded [context, parameters]

theorem error_selection (dim choice k : Nat) :
    ((generated dim).draft.bounds (parameters choice k)).error =
      if choice = 0 then RzTruncationPacket.error k else RzTruncationPacket.error (k+1) := by
  change (if guard.eval (parameters choice k) [] then
    (_ : ScopedProductionCore.Bounds) else _).error = _
  conv_lhs => simp only [apply_ite]
  change (if guard.eval (parameters choice k) [] then
    RzTruncationPacket.error k else RzTruncationPacket.error (k+1)) = _
  simp [guard, parameters, GPred.eval, nexpr_eval]

theorem guard_selection (dim choice k : Nat) :
    (generated dim).draft.guards (parameters choice k) = if choice = 0 then [0] else [2] := by
  change (if guard.eval (parameters choice k) [] then [0] else [2]) = _
  simp [guard, parameters, GPred.eval, nexpr_eval]

theorem nonzero_error (dim choice k : Nat) :
    0 < ((generated dim).draft.bounds (parameters choice k)).error := by
  rw [error_selection]
  split <;> exact RzTruncationPacket.error_pos _

theorem correct (dim choice k : Nat) (hfit : 16 < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 3 [] dim (parameters choice k) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit 4) (.lit 7) (.lit 16)
        (parameters choice k) target = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 16 7 7) actual S J
          (if choice = 0 then RzTruncationPacket.error k else RzTruncationPacket.error (k+1)) := by
  simpa only [error_selection] using
    ((generated dim).correct (parameters choice k) (conditions dim choice k hfit)).2

theorem both_branches_admitted :
    (generated 17).draft.conditions (parameters 0 7) ∧
    (generated 17).draft.conditions (parameters 1 7) :=
  ⟨conditions 17 0 7 (by omega), conditions 17 1 7 (by omega)⟩

#verify_clean generated
#verify_clean conditions
#verify_clean error_selection
#verify_clean guard_selection
#verify_clean nonzero_error
#verify_clean correct
#verify_clean both_branches_admitted

end FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedBranchRegression
