import FormalRV.QParamSpecPPM.CertifiedFrontend
import FormalRV.Audit.CompilationApproximation_2026_09_05.CitedLoopFrontendRegression

/-! End-to-end retained-loop compilation without a manually supplied layout catalog. The
existing source, target, admission statement and compiler conclusion remain unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedCompilerRegression

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open CitedLoopFrontendRegression

noncomputable def generated : CertifiedCompiler.Generated context [targetGadget] 3 source :=
  (CertifiedFrontend.compile context [targetGadget] rfl (CertifiedFrontend.localBodies context)
    3 source).get (by qppm_kernel_rfl)

noncomputable def generatedH : CertifiedCompiler.Generated context [targetGadget] 3 sourceH :=
  (CertifiedFrontend.compile context [targetGadget] rfl (CertifiedFrontend.localBodies context)
    3 sourceH).get (by qppm_kernel_rfl)

theorem conditions_unchanged (env : VarEnv) :
    generated.draft.conditions env = draft.conditions env := by
  qppm_kernel_rfl

theorem bounds_unchanged (env : VarEnv) : generated.draft.bounds env = draft.bounds env := by
  qppm_kernel_rfl

theorem conditionsH_unchanged (env : VarEnv) :
    generatedH.draft.conditions env = draftH.conditions env := by
  qppm_kernel_rfl

attribute [local irreducible] generated generatedH

theorem raw_eq : generated.compiled.raw = target :=
  generated.raw_eq (by qppm_kernel_rfl)

theorem compiler_correct (n : Nat) (hn : n ≤ 5) :
    ∃ S actual : BaseCom 8,
      PendingCompiler.SourceAt [sourceGadget] 3 [] 8 (parameters n) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate [targetGadget] 3 [] 8
        (.lit 5) (.lit 6) (.lit 7) (parameters n) target = some actual ∧
      ∃ J : DensityMat 8 → DensityMat 8,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool 7 (generated.draft.lo (parameters n))
            (generated.draft.hi (parameters n)))
          actual S J (generated.draft.bounds (parameters n)).error :=
  by
    have h := (generated.correct (parameters n)
      ((conditions_unchanged _).mpr (conditions n hn))).2
    simpa only [raw_eq] using h

theorem zero_trip_missing_refused :
    (CertifiedFrontend.build context (fun _ _ _ _ _ _ _ _ ↦ none) 3 3
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      (.forRange "i" (.lit 0) (.lit 0) sourceBody)
      (.forRange "i" (.lit 0) (.lit 0) targetBody)).isSome = false := by
  qppm_kernel_rfl

#verify_clean generated
#verify_clean generatedH
#verify_clean conditions_unchanged
#verify_clean bounds_unchanged
#verify_clean conditionsH_unchanged
#verify_clean raw_eq
#verify_clean compiler_correct
#verify_clean zero_trip_missing_refused

end FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedCompilerRegression
