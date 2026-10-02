import FormalRV.QParamSpecPPM.CertifiedFuelCatalog
import FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedApproximationRegression

/-! Reuse the positive-error retained-call certificate without recompiling or rebuilding its
proof. The source groundness premise is checked, and the error is unchanged. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedFuelRegression

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM CitedCallApproximation

theorem ground : FormalRV.QParam.groundAfter sourceGs 3 sourceCall = true := by
  qppm_kernel_rfl

noncomputable def generated : CertifiedCompiler.Generated
    { CertifiedApproximationRegression.context with tf := 8 } rawGs 9 sourceCall :=
  CertifiedFuel.increaseGenerated CertifiedApproximationRegression.generated 9 8 ground
    (by decide) (by decide)

theorem conditions (k : Nat) : generated.draft.conditions (parameters k) :=
  CertifiedApproximationRegression.conditions k

theorem bounds_eq (k : Nat) : generated.draft.bounds (parameters k) = bounds k :=
  CertifiedApproximationRegression.bounds_eq k

theorem record_interval (k : Nat) :
    generated.draft.lo (parameters k) = 2 ∧ generated.draft.hi (parameters k) = 2 :=
  CertifiedApproximationRegression.record_interval k

attribute [local irreducible] generated

theorem raw_eq : generated.compiled.raw = targetCall :=
  generated.raw_eq (by qppm_kernel_rfl)

theorem compiler_correct (k : Nat) :
    ∃ S actual : BaseCom 4,
      PendingCompiler.SourceAt sourceGs 9 [] 4 (parameters k) 0 sourceCall S ∧
      ScopedInterpretation.denote Synthesis.truncate rawGs 8 [] 4
        (.lit 2) (.lit 2) (.lit 3) (parameters k) targetCall = some actual ∧
      ∃ J : DensityMat 4 → DensityMat 4,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 3 2 2) actual S J
          (2 * (Real.pi / (2 : ℝ) ^ k)) := by
  have h := (generated.correct (parameters k) (conditions k)).2
  simpa only [raw_eq, (record_interval k).1, (record_interval k).2, bounds_eq,
    bounds, ScopedPacketProducer.rzBounds] using h

#verify_clean ground
#verify_clean generated
#verify_clean conditions
#verify_clean bounds_eq
#verify_clean record_interval
#verify_clean raw_eq
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedFuelRegression
