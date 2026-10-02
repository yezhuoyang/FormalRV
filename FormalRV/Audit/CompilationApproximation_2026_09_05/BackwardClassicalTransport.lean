import FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalRegression
import FormalRV.QParamSpecPPM.ClosedProductionVMAdmission

/-! Complete compiler and VM admission for the descending measurement/feedforward client.
The only quantum specification input is the assumed-proved source specification. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM BackwardClassicalRegression

-- Reuse the sealed-certificate pattern: applying its theorem must not rerun production.
attribute [local irreducible] generated

theorem correct (dim n k : Nat) (hfit : 14*n < dim) :
    ∃ S actual : BaseCom dim, ∃ c : Circ,
      PendingCompiler.SourceAt [] 8 [] dim (parameters n k) 0 source S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [] 128 [] dim
        (.lit (2*n)) (.lit (5*n)) (.lit (14*n)) (parameters n k) target = some actual ∧
      ToCirc.toCircFresh (.lit (2*n)) (.lit (5*n)) (.lit (14*n))
        (generated dim n).target.out = some c ∧
      c.toBaseCom [] dim (parameters n k) 0 = some actual ∧
      (CircuitRecordSSA.writes (parameters n k) [] c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes (parameters n k) [] c, r < 14*n) ∧
      ClosedProductionFrontend.VMExecution (generated dim n).target.out
        (parameters n k) [] (capacity n) ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool (14*n) (5*n) (5*n+9*n))
          actual S J ((generated dim n).draft.bounds (parameters n k)).error := by
  simpa only [(record_interval dim n k).1, (record_interval dim n k).2] using
    (generated dim n).correct_with_vm (parameters n k) (conditions dim n k hfit)
      (records dim n k) (capacity n) (admitted dim n k)

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

theorem source_spec (dim n k : Nat) (hfit : 14*n < dim)
    (de : DefEnv) (F : Nat) (sc : Ctx) (input : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom dim, PendingCompiler.SourceAt [] 8 [] dim (parameters n k) 0 source S →
      SpecErrorResolved.approxSpecTriple input de F sc dim S)
    (hi : GuardedSpecTransport.Inputs de F sc dim input compiler continuity (2*n)
      ((generated dim n).draft.guards (parameters n k))
      (RegionComposition.pool (14*n) (5*n) (5*n+9*n))
      ((generated dim n).draft.bounds (parameters n k)).error
      ((generated dim n).draft.bounds (parameters n k)).junkAmp) :
    ∃ S actual : BaseCom dim, ∃ c : Circ,
      PendingCompiler.SourceAt [] 8 [] dim (parameters n k) 0 source S ∧
      ClosedBranchInterpretation.denote Synthesis.truncate [] 128 [] dim
        (.lit (2*n)) (.lit (5*n)) (.lit (14*n)) (parameters n k) target = some actual ∧
      ToCirc.toCircFresh (.lit (2*n)) (.lit (5*n)) (.lit (14*n))
        (generated dim n).target.out = some c ∧
      c.toBaseCom [] dim (parameters n k) 0 = some actual ∧
      (CircuitRecordSSA.writes (parameters n k) [] c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes (parameters n k) [] c, r < 14*n) ∧
      ClosedProductionFrontend.VMExecution (generated dim n).target.out
        (parameters n k) [] (capacity n) ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity input)
        de F sc dim actual := by
  apply (generated dim n).approximate_source_with_vm (parameters n k)
    (conditions dim n k hfit) (records dim n k) (capacity n) (admitted dim n k)
    de F sc input compiler continuity hs
  simpa only [(record_interval dim n k).1, (record_interval dim n k).2] using hi

theorem zero_trip (dim k : Nat) (hfit : 0 < dim) :
    (generated dim 0).draft.conditions (parameters 0 k) ∧
    ((generated dim 0).draft.bounds (parameters 0 k)).error = 0 ∧
    AccessCapacity.Admitted (generated dim 0).target.out (parameters 0 k) [] (capacity 0) := by
  refine ⟨conditions dim 0 k (by simpa using hfit), ?_, admitted dim 0 k⟩
  qppm_kernel_rfl

#verify_clean correct
#verify_clean source_spec
#verify_clean zero_trip

end FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalTransport
