import FormalRV.QParamSpecPPM.CertifiedFrontend
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallApproximation

/-! A retained parameterized call produced automatically, including its strictly positive
truncation error. No manually assembled Checked derivation is used by the new endpoint. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedApproximationRegression

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open CitedCallApproximation

def context : ProductionDraft.Context :=
  ⟨sourceGs, rawGs, targetGs, Synthesis.truncate, 2, [], 4, 2, 3, .lit 2, .lit 2, .lit 3⟩

noncomputable def generated : CertifiedCompiler.Generated context rawGs 3 sourceCall :=
  (CertifiedFrontend.compile context rawGs library_resolved
    (CertifiedFrontend.localBodies context) 3 sourceCall).get (by qppm_kernel_rfl)

theorem conditions (k : Nat) : generated.draft.conditions (parameters k) := by
  qppm_discharge_conditions [parameters, context, GExpr.subst]

theorem bounds_eq (k : Nat) : generated.draft.bounds (parameters k) = bounds k := by
  qppm_kernel_rfl

theorem record_interval (k : Nat) :
    generated.draft.lo (parameters k) = 2 ∧ generated.draft.hi (parameters k) = 2 := by
  constructor <;> qppm_kernel_rfl

attribute [local irreducible] generated

theorem raw_eq : generated.compiled.raw = targetCall :=
  generated.raw_eq (by qppm_kernel_rfl)

theorem error_retained (k : Nat) :
    (generated.draft.bounds (parameters k)).error = 2 * (Real.pi / (2 : ℝ) ^ k) ∧
      0 < (generated.draft.bounds (parameters k)).error := by
  rw [bounds_eq]
  exact CitedCallApproximation.error_retained k

theorem compiler_correct (k : Nat) :
    ∃ S actual : BaseCom 4,
      PendingCompiler.SourceAt sourceGs 3 [] 4 (parameters k) 0 sourceCall S ∧
      ScopedInterpretation.denote Synthesis.truncate rawGs 2 [] 4
        (.lit 2) (.lit 2) (.lit 3) (parameters k) targetCall = some actual ∧
      ∃ J : DensityMat 4 → DensityMat 4,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 3 2 2) actual S J
          (2 * (Real.pi / (2 : ℝ) ^ k)) := by
  have h := (generated.correct (parameters k) (conditions k)).2
  simpa only [raw_eq, (record_interval k).1, (record_interval k).2,
    (error_retained k).1] using h

#verify_clean generated
#verify_clean conditions
#verify_clean bounds_eq
#verify_clean record_interval
#verify_clean raw_eq
#verify_clean error_retained
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedApproximationRegression
