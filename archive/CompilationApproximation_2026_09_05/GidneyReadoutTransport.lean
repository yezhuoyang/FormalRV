import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutSpecs
import FormalRV.QParamSpecPPM.ScopedExecutionAdmission
import FormalRV.QParamSpecPPM.ClosedProductionExactSpec

/-! A source-only quantum-spec endpoint for both actual readout gadgets, joined to the
same saved execution's fresh records and path-sensitive VM admission. The source quantum
row is exact; the compiler discrepancy is proved zero. General inherited-error transport
is exposed separately and never discards a nonzero error. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open GidneyReadoutProduction GidneyReadoutSpecs

attribute [local irreducible] generated

theorem public_width (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) :
    (SSAReservation.width .c (generated xBasis dim n ae).target.out).eval (parameters n) ae = n := by
  rw [output_pin]
  cases xBasis <;> qppm_reduce_resource_syntax <;>
    simp [SSAReservation.width,SSAReservation.destination,ToCirc.recordPitch,
      FormalRV.QParam.ExprBounds.upperBound,FormalRV.Symbolic.NExpr.freeVars,nexpr_eval,parameters]

/-- Public handles are zero-origin relative to their explicit placement offset, with
lossless reconstruction. This is not a renaming of the saved program's physical wires. -/
theorem public_zero_origin (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) :
    let records := SSAReservation.writes .c (parameters n) ae
      (generated xBasis dim n ae).target.out
    SSAReservation.Within 0 n (records.map (fun r ↦ r-n)) ∧
      (records.map (fun r ↦ r-n)).map (fun r ↦ n+r) = records := by
  have h := SSAReservation.conditions_sound .c _ (parameters n) ae n
    (ssa xBasis dim n ae .c)
  rw [public_width] at h
  exact ScopedExecutionAdmission.relative_indices h

structure Execution (xBasis : Bool) (dim n : Nat) (ae : ArrEnv)
    (actual : BaseCom dim) where
  circuit : Circ
  denotes : ClosedBranchInterpretation.denote Synthesis.truncate [] 128 ae dim
    (.lit (2*n)) (.lit (5*n)) (.lit (14*n)) (parameters n) (target xBasis) = some actual
  allocation : ToCirc.toCircFresh (.lit (2*n)) (.lit (5*n)) (.lit (14*n))
    (generated xBasis dim n ae).target.out = some circuit
  interpretation : circuit.toBaseCom ae dim (parameters n) 0 = some actual
  records : (CircuitRecordSSA.writes (parameters n) ae circuit).Nodup
  capacity : ∀ r ∈ CircuitRecordSSA.writes (parameters n) ae circuit, r < 14*n
  vm : ClosedProductionFrontend.VMExecution (generated xBasis dim n ae).target.out
    (parameters n) ae (GidneyReadoutProduction.capacity xBasis n)

theorem correct (xBasis : Bool) (dim n : Nat) (ae : ArrEnv) (hfit : 14*n < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim (parameters n) 0 (source xBasis) S ∧
      Nonempty (Execution xBasis dim n ae actual) ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool (14*n) (5*n) (5*n+(if xBasis then 9 else 0)*n))
          actual S J 0 := by
  obtain ⟨S,actual,c,hs,hd,hc,hb,hssa,hcap,hq⟩ :=
    (generated xBasis dim n ae).correct_with_records (parameters n)
      (conditions xBasis dim n ae hfit) n (GidneyReadoutProduction.records xBasis dim n ae)
  refine ⟨S,actual,hs,⟨⟨c,hd,hc,hb,hssa,hcap,(admitted xBasis dim n ae).execution⟩⟩,?_⟩
  simpa only [(record_interval xBasis dim n ae).1,(record_interval xBasis dim n ae).2,
    error_zero xBasis dim n ae (parameters n)] using hq

theorem source_spec (xBasis : Bool) (dim n F : Nat) (ae : ArrEnv) (hfit : 14*n < dim)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim (parameters n) 0 (source xBasis) S →
      SpecErrorResolved.approxSpecTriple (sourceSpec xBasis) sourceDefs F
        (specContext dim n) dim S) :
    ∃ actual : BaseCom dim, Nonempty (Execution xBasis dim n ae actual) ∧
      SpecErrorResolved.approxSpecTriple (targetSpec xBasis) sourceDefs F
        (specContext dim n) dim actual := by
  obtain ⟨S,actual,_,hex,_⟩ := correct xBasis dim n ae hfit
  obtain ⟨S',actual',_,hd,hq⟩ :=
    (generated xBasis dim n ae).spatial_exact_source (parameters n)
      (conditions xBasis dim n ae hfit) sourceDefs F (specContext dim n)
      (sourceSpec xBasis) none source_proof (by
        simpa only [error_zero xBasis dim n ae (parameters n)] using spatial xBasis dim n F ae)
  have same : actual' = actual := Option.some.inj (hd.symm.trans hex.some.denotes)
  subst actual'
  exact ⟨actual,hex,saved_quantum xBasis sourceDefs F (specContext dim n) dim actual hq⟩

theorem original_source (xBasis : Bool) (dim n F : Nat) (ae : ArrEnv) (hfit : 14*n < dim)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim (parameters n) 0 (source xBasis) S →
      specTriple (sourceSpec xBasis) sourceDefs F (specContext dim n) dim S) :
    ∃ actual : BaseCom dim, Nonempty (Execution xBasis dim n ae actual) ∧
      SpecErrorResolved.approxSpecTriple (targetSpec xBasis) sourceDefs F
        (specContext dim n) dim actual := by
  apply source_spec xBasis dim n F ae hfit
  intro S hs
  apply SpecErrorResolved.spec_of_old
  apply (ApproximateSpec.approxSpecTriple_no_error_iff (sourceSpec xBasis) sourceDefs F
    (specContext dim n) dim S ?_).mpr (source_proof S hs)
  intro post hp
  rw [(source_fields xBasis).2.2] at hp
  cases hp
  rfl

/-- Arbitrary source-error annotations use the existing additive emitter. Unlike the exact
saved rows above, they require a proved continuity allowance; none is replaced by zero. -/
theorem approximate_source (xBasis : Bool) (dim n F : Nat) (ae : ArrEnv) (hfit : 14*n < dim)
    (de : DefEnv) (sc : Ctx) (input : SpecBlock) (continuity : SExpr)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim (parameters n) 0 (source xBasis) S →
      SpecErrorResolved.approxSpecTriple input de F sc dim S)
    (inputs : GuardedSpecTransport.Inputs de F sc dim input none continuity (2*n)
      ((generated xBasis dim n ae).draft.guards (parameters n))
      (RegionComposition.pool (14*n) (5*n) (5*n+(if xBasis then 9 else 0)*n)) 0
      ((generated xBasis dim n ae).draft.bounds (parameters n)).junkAmp) :
    ∃ actual : BaseCom dim, Nonempty (Execution xBasis dim n ae actual) ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block none continuity input)
        de F sc dim actual := by
  obtain ⟨S,actual,c,hs,hd,hc,hb,hssa,hcap,hq⟩ :=
    (generated xBasis dim n ae).approximate_source_with_records (parameters n)
      (conditions xBasis dim n ae hfit) n (GidneyReadoutProduction.records xBasis dim n ae)
      de F sc input none continuity source_proof (by
        simpa only [(record_interval xBasis dim n ae).1,(record_interval xBasis dim n ae).2,
          error_zero xBasis dim n ae (parameters n)] using inputs)
  exact ⟨actual,⟨⟨c,hd,hc,hb,hssa,hcap,(admitted xBasis dim n ae).execution⟩⟩,hq⟩

#verify_clean public_width
#verify_clean public_zero_origin
#verify_clean correct
#verify_clean source_spec
#verify_clean original_source
#verify_clean approximate_source

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutTransport
