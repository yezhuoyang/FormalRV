import FormalRV.QParamSpecPPM.CitedDraftInterop
import FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownDraftRegression

/-! Compose a retained descending approximate loop with a forward statement. The compiler
endpoint retains the loop's positive error sum through the mixed proof interface. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedInteropRegression

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionConditions
open CitedDownDraftRegression (context parameters)
open CitedCallApproximation (sourceGs rawGs targetGs library_resolved)
open ScopedProductionCore (Bounds)

noncomputable def first : CitedCallDraft.Draft context 3 3
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
    CitedDownDraftRegression.source CitedDownDraftRegression.target :=
  CitedCallDraft.ofBackward CitedDownDraftRegression.draft

noncomputable def last : CitedCallDraft.Draft context 3 3 first.after first.records
    (.lit 0) (.X (.lit 0)) (.frameP [⟨.lit 0, .x, .q⟩]) :=
  (CitedCallFrontend.localDraft context 3 3 first.after first.records (.lit 0)
    (.X (.lit 0)) (.frameP [⟨.lit 0, .x, .q⟩])).get
    (by qppm_kernel_rfl)

def source : Circ := .seq CitedDownDraftRegression.source (.X (.lit 0))
def target : QParamPPMAST :=
  .app CitedDownDraftRegression.target (.frameP [⟨.lit 0, .x, .q⟩])

noncomputable def draft : CitedCallDraft.Draft context 4 4
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target := CitedCallDraft.seq first last

theorem conditions (n : Nat) : draft.conditions (parameters n) := by
  qppm_discharge_conditions [parameters, context, GExpr.subst]

theorem last_bounds (env : VarEnv) : last.bounds env = Bounds.exact := by qppm_kernel_rfl

theorem error_sum (n : Nat) : (draft.bounds (parameters n)).error =
    ((List.range n).map RzTruncationPacket.error).sum := by
  change ((first.bounds (parameters n)).seq (last.bounds (parameters n))).error = _
  rw [last_bounds]
  simpa only [Bounds.seq, Bounds.exact, one_mul, zero_mul, add_zero] using
    CitedDownDraftRegression.error_sum n

def compiled : CitedCompile.At Synthesis.truncate source :=
  (CitedCompile.compile Synthesis.truncate source).get (by qppm_kernel_rfl)

theorem error_positive : 0 < (draft.bounds (parameters 1)).error := by
  rw [error_sum]
  simpa using RzTruncationPacket.error_pos 0

theorem compiler_correct (n : Nat) :
    ∃ S actual : FormalRV.Framework.BaseCom 4,
      PendingCompiler.SourceAt sourceGs 4 [] 4 (parameters n) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate rawGs 4 [] 4
        (.lit 2) (.lit 2) (.lit 3) (parameters n) compiled.raw = some actual ∧
      ∃ J : FormalRV.Framework.DensityMat 4 → FormalRV.Framework.DensityMat 4,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool 3 (draft.lo (parameters n)) (draft.hi (parameters n)))
          actual S J ((List.range n).map RzTruncationPacket.error).sum := by
  have h := CitedCompilerCorrectness.correct compiled library_resolved
    (draft.checked (parameters n) (conditions n))
  simpa only [error_sum] using h.2

#verify_clean draft
#verify_clean conditions
#verify_clean last_bounds
#verify_clean error_sum
#verify_clean error_positive
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedInteropRegression
