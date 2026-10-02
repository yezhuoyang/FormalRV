import FormalRV.QParamSpecPPM.ClosedProductionSemantics
import FormalRV.QParamSpecPPM.ClosedProductionConditions

/-! Automatic compilation certificates for descending bodies that allocate private records
and incur approximation error. Source correctness is supplied only at specification transport. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardProductionRegression

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)

def parameters (n k : Nat) : VarEnv := [("n", n), ("k", k)]

def context (dim n : Nat) : ProductionDraft.Context :=
  ⟨[], [], [], Synthesis.truncate, 128, [], dim, 2, 2+12*n,
    .lit 2, .lit (2+3*n), .lit (2+12*n)⟩

def body : Circ := .seq (.H (.lit 1)) (.Rz (.lit 1) (.var "k"))
def source : Circ := .forRangeDown "i" (.var "n") body
def target : QParamPPMAST := (Circ.toQParamPPMAST source).getD .nop

noncomputable def generated (dim n : Nat) :
    ClosedProductionFrontend.Generated (context dim n) 4 source [] target :=
  (ClosedProductionFrontend.build (context dim n) 4 source [] target).get
    (by qppm_kernel_rfl)

theorem conditions (dim n k : Nat) (hfit : 2+12*n < dim) :
    (generated dim n).draft.conditions (parameters n k) := by
  qppm_solve_closed [context, parameters, body]

theorem record_interval (dim n k : Nat) :
    (generated dim n).draft.lo (parameters n k) = 2+3*n ∧
    (generated dim n).draft.hi (parameters n k) = 2+3*n+9*n := by
  constructor <;> qppm_kernel_rfl

theorem approximate_flag (dim n : Nat) : (generated dim n).draft.isExact = false := by
  qppm_kernel_rfl

-- Apply the checked certificate through its interface without rebuilding the producer.
attribute [local irreducible] generated

theorem correct (dim n k : Nat) (hfit : 2+12*n < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 4 [] dim (parameters n k) 0 source S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [] 128 [] dim
        (.lit 2) (.lit (2+3*n)) (.lit (2+12*n)) (parameters n k) target = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool (2+12*n) (2+3*n) (2+3*n+9*n))
          actual S J ((generated dim n).draft.bounds (parameters n k)).error := by
  have h := ((generated dim n).correct (parameters n k) (conditions dim n k hfit)).2
  simpa only [(record_interval dim n k).1, (record_interval dim n k).2] using h

def guardedSource : Circ := .forRangeDown "i" (.var "n") (.cif (.lit 0) body)
def guardedTarget : QParamPPMAST := (Circ.toQParamPPMAST guardedSource).getD .nop

noncomputable def guarded (dim n : Nat) :
    ClosedProductionFrontend.Generated (context dim n) 5 guardedSource [] guardedTarget :=
  (ClosedProductionFrontend.build (context dim n) 5 guardedSource [] guardedTarget).get
    (by qppm_kernel_rfl)

theorem guarded_conditions (dim n k : Nat) (hfit : 2+12*n < dim) :
    (guarded dim n).draft.conditions (parameters n k) := by
  qppm_solve_closed [context, parameters, body]

theorem zero_trip (dim k : Nat) (hfit : 2 < dim) :
    (generated dim 0).draft.conditions (parameters 0 k) ∧
    ((generated dim 0).draft.bounds (parameters 0 k)).error = 0 := by
  refine ⟨conditions dim 0 k (by simpa using hfit), ?_⟩
  qppm_kernel_rfl

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

theorem source_spec (dim n k : Nat) (hfit : 2+12*n < dim)
    (de : DefEnv) (F : Nat) (sc : Ctx) (input : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom dim, PendingCompiler.SourceAt [] 4 [] dim (parameters n k) 0 source S →
      SpecErrorResolved.approxSpecTriple input de F sc dim S)
    (hi : GuardedSpecTransport.Inputs de F sc dim input compiler continuity 2
      ((generated dim n).draft.guards (parameters n k))
      (RegionComposition.pool (2+12*n) (2+3*n) (2+3*n+9*n))
      ((generated dim n).draft.bounds (parameters n k)).error
      ((generated dim n).draft.bounds (parameters n k)).junkAmp) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 4 [] dim (parameters n k) 0 source S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [] 128 [] dim
        (.lit 2) (.lit (2+3*n)) (.lit (2+12*n)) (parameters n k) target = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity input)
        de F sc dim actual := by
  apply (generated dim n).approximate_source (parameters n k) (conditions dim n k hfit)
    de F sc input compiler continuity hs
  simpa only [(record_interval dim n k).1, (record_interval dim n k).2] using hi

#verify_clean generated
#verify_clean conditions
#verify_clean record_interval
#verify_clean approximate_flag
#verify_clean correct
#verify_clean guarded
#verify_clean guarded_conditions
#verify_clean zero_trip
#verify_clean source_spec

end FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardProductionRegression
