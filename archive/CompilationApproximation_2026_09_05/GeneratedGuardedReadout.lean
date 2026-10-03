import FormalRV.QParamSpecPPM.GuardedProductionConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.GuardedReadoutDraft

/-! Parametric compilation of the saved Cain/Xu exponent readout, including resource-allocating
conditional CX and its final applied X frame. Only address arithmetic is supplied by this client. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedGuardedReadout

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.GuardedProductionFrontend

theorem conditions (dim D w nm base rec cb : Nat)
    (hqr : base+nm*w ≤ rec) (hrc : rec+nm*w ≤ cb) (hc : cb+nm*w ≤ D)
    (hfit : D+12*(nm*w) < dim) :
    (generated dim D (nm*w)).draft.conditions (parameters w nm base rec cb) := by
  qppm_solve_guarded [parameters, context]

theorem zero_error (dim D w nm base rec cb : Nat) :
    ((generated dim D (nm*w)).draft.bounds (parameters w nm base rec cb)).error = 0 :=
  (generated dim D (nm*w)).draft.error_zero rfl _

set_option maxHeartbeats 6000000 in
theorem resource_interval (dim D w nm base rec cb : Nat) :
    (generated dim D (nm*w)).draft.lo (parameters w nm base rec cb) = D+3*(nm*w) ∧
    (generated dim D (nm*w)).draft.hi (parameters w nm base rec cb) = D+12*(nm*w) := by
  constructor
  · rfl
  · change D+3*(nm*w) + 9*(nm*w-0) = D+12*(nm*w)
    omega

theorem retained_records (dim D w nm base rec cb : Nat) :
    (generated dim D (nm*w)).draft.guards (parameters w nm base rec cb) =
      (List.range (nm*w)).flatMap (fun k ↦ [cb+k]) := by
  change (List.range (nm*w-0)).flatMap (fun k ↦ [] ++ [(cb+(0+k))]) = _
  simp only [Nat.sub_zero, Nat.zero_add, List.nil_append]

theorem correct (dim D w nm base rec cb : Nat)
    (hqr : base+nm*w ≤ rec) (hrc : rec+nm*w ≤ cb) (hc : cb+nm*w ≤ D)
    (hfit : D+12*(nm*w) < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 5 [] dim (parameters w nm base rec cb) 0 cain_source.body S ∧
      ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit (D+3*(nm*w)))
        (.lit (D+12*(nm*w))) (parameters w nm base rec cb) cain_target.body = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool (D+12*(nm*w))
          ((generated dim D (nm*w)).draft.lo (parameters w nm base rec cb))
          ((generated dim D (nm*w)).draft.hi (parameters w nm base rec cb))) actual S J 0 := by
  simpa only [zero_error] using ((generated dim D (nm*w)).correct
    (parameters w nm base rec cb) (conditions dim D w nm base rec cb hqr hrc hc hfit)).2

theorem nonvacuous : (generated 31 6 2).draft.conditions (parameters 1 2 0 2 4) :=
  conditions 31 6 1 2 0 2 4 (by omega) (by omega) (by omega) (by omega)

#verify_clean conditions
#verify_clean zero_error
#verify_clean resource_interval
#verify_clean retained_records
#verify_clean correct
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedGuardedReadout
