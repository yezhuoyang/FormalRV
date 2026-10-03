import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.ScopedProductionBounds
import FormalRV.Audit.CompilationApproximation_2026_09_05.NestedRzProduction

/-! The nested-call regression now asks the frontend to generate its entire admission.
The client proves only generated conditions and scalar budget simplifications. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRzAdmission

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft
open FormalRV.QParamSpecPPM.ProductionFrontend
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.Audit.CompilationApproximation_2026_09_05.NestedRzProduction

def context (dim q : Nat) : Context :=
  ⟨gs, rawGs, pgs, Synthesis.truncate, 64, [], dim, q+1, q+1,
    .lit (q+1), .lit (q+1), .lit (q+1)⟩

noncomputable def generated (dim q : Nat) :
    Generated (context dim q) 5 ⟨.lit 0, []⟩ (.lit 0) source :=
  (build (context dim q) 5 ⟨.lit 0, []⟩ (.lit 0) source).get (by rfl)

theorem conditions (dim q j n : Nat) (hfit : q+1 < dim) :
    (generated dim q).draft.conditions (env q j n) := by
  qppm_reduce_conditions
  simp [env, nexpr_eval, hfit]

theorem budget (dim q j n : Nat) : (generated dim q).draft.bounds (env q j n) =
    NestedRzProduction.budget j n := by
  change Bounds.loop (fun i ↦ Bounds.exact.seq
    ⟨RzTruncationPacket.error (j+(0+i)), 1, 1, 1⟩) (n-0) = _
  simp [Bounds.seq, Bounds.exact, NestedRzProduction.budget]

theorem intervals (dim q j n : Nat) :
    (generated dim q).draft.lo (env q j n) = q+1 ∧
      (generated dim q).draft.hi (env q j n) = q+1 := by
  change q+1 = q+1 ∧ q+1+0*(n-0) = q+1
  simp

theorem correct (dim q j n : Nat) (hfit : q+1 < dim) :
    Circ.toQParamPPMAST source = some raw ∧ ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt gs 5 [] dim (env q j n) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate rawGs 64 [] dim (.lit (q+1))
        (.lit (q+1)) (.lit (q+1)) (env q j n) raw = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool (q+1) (q+1) (q+1)) actual S J
          (((List.range n).map (fun i ↦ RzTruncationPacket.error (j+i))).sum) := by
  have h := (generated dim q).correct rawGs rfl (env q j n) (conditions dim q j n hfit)
  rw [budget, NestedRzProduction.error_sum, (intervals dim q j n).1,
    (intervals dim q j n).2] at h
  exact h

theorem missing_argument_rejected (dim q : Nat) :
    (build (context dim q) 5 ⟨.lit 0, []⟩ (.lit 0)
      (.call "outer" [.var "q"] MapExpr.idM)).isSome = false := rfl

theorem zero_trip_missing_call_rejected (dim q : Nat) :
    (build (context dim q) 5 ⟨.lit 0, []⟩ (.lit 0)
      (.forRange "i" (.lit 0) (.lit 0)
        (.call "missing" [] MapExpr.idM))).isSome = false := rfl

theorem nonzero_below_one (dim q : Nat) :
    0 < ((generated dim q).draft.bounds (env q 7 2)).error ∧
      ((generated dim q).draft.bounds (env q 7 2)).error < 1 := by
  rw [budget]
  exact NestedRzProduction.nonzero_below_one

#verify_clean generated
#verify_clean conditions
#verify_clean budget
#verify_clean intervals
#verify_clean correct
#verify_clean missing_argument_rejected
#verify_clean zero_trip_missing_call_rejected
#verify_clean nonzero_below_one

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRzAdmission
