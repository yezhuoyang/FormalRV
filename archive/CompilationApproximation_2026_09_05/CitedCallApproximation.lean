import FormalRV.QParamSpecPPM.CitedCallProducer
import FormalRV.QParamSpecPPM.CitedCompile
import FormalRV.QParamSpecPPM.CitedCompilerCorrectness
import FormalRV.QParamSpecPPM.KernelSyntax

/-! A symbolic-depth approximation crosses an actual, parameterized source/target call.
The local theorem is the existing Rz truncation packet. No algorithm is reproved, and the
positive error is retained for every depth rather than replaced by an exact assertion. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallApproximation

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.CitedCallProducer

def phase : GadgetDef := ⟨"phase", ["q", "k"], .Rz (.var "q") (.var "k"), ""⟩
def sourceGs : GadgetEnv := [phase]
def rawPhase : PPMGadget :=
  ⟨"phase", phase.params, (Circ.toQParamPPMAST phase.body).get (by qppm_kernel_rfl)⟩
def rawGs : PPMGadgetEnv := [rawPhase]
def targetPhase : PPMGadget := ⟨"phase", phase.params, .nop⟩
def targetGs : PPMGadgetEnv := [targetPhase]
def arguments : List GExpr := [.lit 1, .var "depth"]
def sourceCall : Circ := .call "phase" arguments MapExpr.idM
def targetCall : QParamPPMAST := .call "phase" arguments MapExpr.idM
def parameters (k : Nat) : VarEnv := [("depth", k)]
def cfg : Placement := ⟨.lit 2, .lit 2, .lit 3, .lit 0⟩
def scope : Scope := ⟨.lit 0, []⟩
def cursor : Cursor := ⟨.lit 0, []⟩
noncomputable def bounds (k : Nat) : ScopedProductionCore.Bounds :=
  ScopedPacketProducer.rzBounds (parameters k) [] (.var "depth")

theorem library_resolved : Synthesis.resolveGadgets Synthesis.truncate rawGs = some targetGs := by
  qppm_kernel_rfl

theorem source_compiles :
    (CitedCompile.compile Synthesis.truncate sourceCall).map CitedCompile.At.resolved =
      some targetCall := by
  qppm_kernel_rfl

theorem body_checked (k : Nat) :
    Checked sourceGs rawGs targetGs [] 4 2 1 cfg (parameters k) scope scope cursor cursor
      0 2 3 2 2 (ScopedCallBoundary.sourceBody phase arguments)
      (ScopedCallBoundary.targetBody targetPhase arguments (.lit 0)) (bounds k) := by
  apply Checked.region (out := .nop) rfl rfl
  exact .rz 1 (parameters k) cursor 3 2 (.lit 1) (.var "depth")
    (by change 1 < 2; decide) (by decide) (by decide) (by decide)

theorem call_checked (k : Nat) :
    Checked sourceGs rawGs targetGs [] 4 3 2 cfg (parameters k) scope scope cursor cursor
      0 2 3 2 2 sourceCall targetCall (bounds k) := by
  exact .call (g := phase) (pg := targetPhase) rfl rfl rfl rfl rfl rfl rfl
    (by decide) (body_checked k)

theorem error_retained (k : Nat) :
    (bounds k).error = 2 * (Real.pi / (2 : ℝ) ^ k) ∧ 0 < (bounds k).error :=
  ⟨rfl, RzTruncationPacket.error_pos k⟩

theorem call_denotes_with_error (k : Nat) :
    ∃ P S : BaseCom 4, ∃ J : DensityMat 4 → DensityMat 4,
      Denotes targetGs [] 4 2 cfg.ancBase cfg.mBase cfg.measAnc (parameters k) targetCall P ∧
      PendingCompiler.SourceAt sourceGs 3 [] 4 (parameters k) 0 sourceCall S ∧
      Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 3 2 2) P S J
        (2 * (Real.pi / (2 : ℝ) ^ k)) := by
  obtain ⟨P, S, J, h⟩ := produce (call_checked k)
  exact ⟨P, S, J, h.denotes⟩

def compiled : CitedCompile.At Synthesis.truncate sourceCall :=
  (CitedCompile.compile Synthesis.truncate sourceCall).get (by qppm_kernel_rfl)

/-- Full compiler endpoint: the scoping pin is derived from the cited call, and the target
is interpreted with the actual compiler-produced library under the chosen synthesis policy. -/
theorem compiler_correct (k : Nat) :
    ∃ S actual : BaseCom 4,
      PendingCompiler.SourceAt sourceGs 3 [] 4 (parameters k) 0 sourceCall S ∧
      ScopedInterpretation.denote Synthesis.truncate rawGs 2 [] 4
        cfg.ancBase cfg.mBase cfg.measAnc (parameters k) targetCall = some actual ∧
      ∃ J : DensityMat 4 → DensityMat 4,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 3 2 2) actual S J
          (2 * (Real.pi / (2 : ℝ) ^ k)) :=
  (CitedCompilerCorrectness.correct compiled library_resolved (call_checked k)).2

#verify_clean library_resolved
#verify_clean source_compiles
#verify_clean call_checked
#verify_clean error_retained
#verify_clean call_denotes_with_error
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallApproximation
