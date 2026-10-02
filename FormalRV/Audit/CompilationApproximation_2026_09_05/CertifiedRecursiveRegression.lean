import FormalRV.QParamSpecPPM.CertifiedRecursiveFrontend
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallApproximation

/-! Two levels of retained calls are certified without a supplied callee proof. Both phase
errors survive composition. The earlier call-free-only provider refuses this same program. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedRecursiveRegression

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open CitedCallApproximation (phase rawPhase targetPhase arguments parameters bounds)

def nested : GadgetDef :=
  ⟨"twice", ["q", "k"], .seq
    (.call "phase" [.var "q", .var "k"] MapExpr.idM)
    (.call "phase" [.var "q", .var "k"] MapExpr.idM), ""⟩

def nestedTarget : PPMGadget :=
  ⟨"twice", ["q", "k"], .app
    (.call "phase" [.var "q", .var "k"] MapExpr.idM)
    (.call "phase" [.var "q", .var "k"] MapExpr.idM)⟩

def rawGs : PPMGadgetEnv := [nestedTarget, rawPhase]

def context : ProductionDraft.Context :=
  ⟨[nested, phase], rawGs, [nestedTarget, targetPhase], Synthesis.truncate,
    4, [], 4, 2, 3, .lit 2, .lit 2, .lit 3⟩

def source : Circ := .call "twice" arguments MapExpr.idM
def target : QParamPPMAST := .call "twice" arguments MapExpr.idM

theorem library : Synthesis.resolveGadgets context.policy rawGs = some context.pgs := by
  qppm_kernel_rfl

noncomputable def generated : CertifiedCompiler.Generated context rawGs 4 source :=
  (CertifiedRecursiveFrontend.compile context rawGs library 4 source).get (by qppm_kernel_rfl)

theorem local_only_refuses :
    (CertifiedFrontend.compile context rawGs library (CertifiedFrontend.localBodies context)
      4 source).isSome = false := by
  qppm_kernel_rfl

theorem conditions (k : Nat) : generated.draft.conditions (parameters k) := by
  qppm_discharge_conditions [parameters, context, GExpr.subst]

theorem bounds_eq (k : Nat) :
    generated.draft.bounds (parameters k) = (bounds k).seq (bounds k) := by
  qppm_kernel_rfl

theorem record_interval (k : Nat) :
    generated.draft.lo (parameters k) = 2 ∧ generated.draft.hi (parameters k) = 2 := by
  constructor <;> qppm_kernel_rfl

attribute [local irreducible] generated

theorem raw_eq : generated.compiled.raw = target :=
  generated.raw_eq (by qppm_kernel_rfl)

theorem error_sum (k : Nat) :
    (generated.draft.bounds (parameters k)).error = (bounds k).error + (bounds k).error := by
  rw [bounds_eq]
  change 1 * (bounds k).error + (bounds k).error * 1 = _
  simp only [one_mul, mul_one]

theorem error_positive (k : Nat) : 0 < (generated.draft.bounds (parameters k)).error := by
  rw [error_sum]
  exact add_pos (CitedCallApproximation.error_retained k).2
    (CitedCallApproximation.error_retained k).2

theorem compiler_correct (k : Nat) :
    ∃ S actual : BaseCom 4,
      PendingCompiler.SourceAt [nested, phase] 4 [] 4 (parameters k) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate rawGs 4 [] 4
        (.lit 2) (.lit 2) (.lit 3) (parameters k) target = some actual ∧
      ∃ J : DensityMat 4 → DensityMat 4,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 3 2 2) actual S J
          ((bounds k).error + (bounds k).error) := by
  have h := (generated.correct (parameters k) (conditions k)).2
  simpa only [raw_eq, (record_interval k).1, (record_interval k).2, error_sum] using h

#verify_clean library
#verify_clean generated
#verify_clean local_only_refuses
#verify_clean conditions
#verify_clean bounds_eq
#verify_clean record_interval
#verify_clean raw_eq
#verify_clean error_sum
#verify_clean error_positive
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.CertifiedRecursiveRegression
