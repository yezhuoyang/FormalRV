import FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseSemantics

/-! Whole recursive execution is assembled from local rotation certificates. The source
specification may already have error. The target obligation is obtained by the reusable
transport theorem, with an explicit compiler budget proportional to invocation depth. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseSpecification

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open RecursivePhaseData RecursivePhaseSemantics

def parameters (k : Nat) : VarEnv := [("k", k)]

theorem root_scoping (n : Nat) :
    ClosedBranchScoping.inlineCallsScoped resolvedGadgets (3*n+3) (target n) =
      some (output (.lit n) n, .lit 0) := by
  have h := scoping n 0 (.lit n) (.var "k") (.lit 0) rfl rfl
  simp only [Nat.add_zero] at h
  simp [ClosedBranchScoping.inlineCallsScoped, target, h]

theorem packet (n dim k : Nat) (ae : ArrEnv) (hfit : 1 < dim) :
    ScopedProgramComposition.Packet sourceGadgets (3*n+3)
      ⟨.lit 1, .lit 1, .lit 1, .lit 0⟩ ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ ae dim (parameters k)
      0 1 1 1 1 (source n) (output (.lit n) n) Com.cskip (sourceCommand dim k n)
      id ((n : ℝ) * RzTruncationPacket.error k) 1 1 1 := by
  refine ⟨?_, allocated n dim (.lit n) _ _ (parameters k) ae, region n dim k hfit⟩
  simpa [source] using source_execution n 0 dim k (parameters k) ae (.lit n) (.var "k")
    rfl (by simp [parameters, nexpr_eval])

/-- No target semantic hypothesis is required: the already proved source spec and the
explicit scalar/locality checks suffice, at every natural recursion depth. -/
theorem specification (n dim k : Nat) (ae : ArrEnv) (hfit : 1 < dim)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (spec : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (source_proof : SpecErrorResolved.approxSpecTriple spec de fuel c dim
      (sourceCommand dim k n))
    (inputs : ScopedApproximateSpecTransport.Inputs de fuel c dim spec compiler continuity
      1 (RegionComposition.pool 1 1 1) ((n : ℝ) * RzTruncationPacket.error k)
      (1 * ExactChannelBounds.factor (resetChain dim (RegionComposition.pool 1 1 1)))) :
    Circ.toQParamPPMAST (source n) = some (target n) ∧
      PendingCompiler.SourceAt sourceGadgets (3*n+3) ae dim (parameters k) 0 (source n)
        (sourceCommand dim k n) ∧
      ∃ actual, ClosedBranchInterpretation.denote Synthesis.truncate rawGadgets (3*n+3)
        ae dim (.lit 1) (.lit 1) (.lit 1) (parameters k) (target n) = some actual ∧
        SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity spec)
          de fuel c dim actual :=
  ClosedBranchInterpretation.approximate_source de fuel c spec compiler continuity
    Synthesis.truncate rawGadgets resolvedGadgets (3*n+3) (.lit 0)
    (program_compilation n) library (program_resolution n) (root_scoping n)
    (packet n dim k ae hfit) source_proof inputs

#verify_clean root_scoping
#verify_clean packet
#verify_clean specification

end FormalRV.Audit.CompilationApproximation_2026_09_05.RecursivePhaseSpecification
