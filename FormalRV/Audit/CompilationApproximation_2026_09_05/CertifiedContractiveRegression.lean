import FormalRV.QParamSpecPPM.CertifiedRecursiveFrontend
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.KernelSyntax

/-! A non-Clifford primitive receives the proved unit bounds through automatic compilation,
without a caller-supplied run certificate. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedContractiveRegression

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

def source : Circ := .Rz (.lit 0) (.lit 2)

def context : ProductionDraft.Context :=
  ⟨[], [], [], Synthesis.truncate, 32, [], 14, 1, 13, .lit 1, .lit 4, .lit 13⟩

theorem library : Synthesis.resolveGadgets context.policy [] = some context.pgs := by
  qppm_kernel_rfl

noncomputable def generated : CertifiedCompiler.Generated context [] 2 source :=
  (CertifiedRecursiveFrontend.compile context [] library 2 source).get (by qppm_kernel_rfl)

theorem non_clifford : CliffordRunContraction.check source = false := by
  qppm_kernel_rfl

theorem bounds_exact : generated.draft.bounds [] = ScopedProductionCore.Bounds.exact := by
  qppm_kernel_rfl

theorem conditions : generated.draft.conditions [] := by
  qppm_discharge_conditions [context]

attribute [local irreducible] generated

theorem compiler_correct :
    ∃ S actual : FormalRV.Framework.BaseCom 14,
      PendingCompiler.SourceAt [] 2 [] 14 [] 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate [] 32 [] 14
        (.lit 1) (.lit 4) (.lit 13) [] generated.compiled.raw = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat 14 → FormalRV.Framework.DensityMat 14,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool 13 (generated.draft.lo []) (generated.draft.hi []))
          actual S J 0 := by
  have h := (generated.correct [] conditions).2
  simpa only [bounds_exact, ScopedProductionCore.Bounds.exact] using h

#verify_clean library
#verify_clean generated
#verify_clean non_clifford
#verify_clean bounds_exact
#verify_clean conditions
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedContractiveRegression
