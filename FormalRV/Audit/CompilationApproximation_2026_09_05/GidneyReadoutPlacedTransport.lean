import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedSpecs
import FormalRV.QParamSpecPPM.ClosedProductionExecution

/-! Source-spec transport for both real readout gadgets at symbolic strided placements.
The client supplies source proofs and explicit layout/capacity; the compiler certificate
supplies quantum correctness, local frames, fresh records and path-sensitive VM admission. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedTransport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open GidneyReadoutLayout GidneyReadoutPlacedSpecs
open GidneyReadoutProduction (source target)
open GidneyReadoutSpecs (sourceSpec targetSpec targetDefs sourceDefs source_fields)
open ApproximateOutcomes

attribute [local irreducible] generated

abbrev Execution (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) (actual : BaseCom dim) :=
  ClosedProductionFrontend.AdmittedExecution (generated xBasis dim p ae) p.values
    (capacity xBasis p) actual

theorem original_quantum (xBasis : Bool) (dim : Nat) (p : Layout) (F : Nat) (ae : ArrEnv)
    (hfit : p.syndrome < dim)
    (hs : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim p.values 0 (source xBasis) S →
      specTriple (sourceSpec xBasis) sourceDefs F (specContext dim p) dim S) :
    ∃ actual : BaseCom dim, Nonempty (Execution xBasis dim p ae actual) ∧
      SpecErrorResolved.approxSpecTriple (targetSpec xBasis) (targetDefs xBasis) F
        (specContext dim p) dim actual := by
  obtain ⟨actual,hex,hq⟩ := (generated xBasis dim p ae).admitted_original_source p.values
    (conditions xBasis dim p ae hfit) p.recordBase (records xBasis dim p ae)
    (origin p) (capacity xBasis p) (admitted xBasis dim p ae)
    sourceDefs F (specContext dim p) (sourceSpec xBasis) none
    (by intro post hp; cases xBasis <;> cases hp <;> rfl) hs (by
      rw [error_zero]
      exact spatial xBasis dim p F ae)
  exact ⟨actual,hex,(GidneyReadoutSpecs.definitions xBasis sourceDefs (targetDefs xBasis) F
    (specContext dim p) dim actual).mp
    (GidneyReadoutSpecs.saved_quantum xBasis sourceDefs F (specContext dim p) dim actual hq)⟩

theorem saved_outcomes (xBasis : Bool) (dim : Nat) (p : Layout) (F : Nat) (ae : ArrEnv)
    (hfit : p.syndrome < dim) (actual : BaseCom dim) (hex : Execution xBasis dim p ae actual)
    (hs : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim p.values 0 (source xBasis) S →
      specOutcomesOf (sourceSpec xBasis) sourceDefs F (specContext dim p) dim S) :
    specOutcomesOf (targetSpec xBasis) (targetDefs xBasis) F (specContext dim p) dim actual := by
  obtain ⟨P,S,J,actual',pk,hd,he⟩ :=
    (generated xBasis dim p ae).execution p.values (conditions xBasis dim p ae hfit)
  have same : actual' = actual := Option.some.inj (hd.symm.trans hex.denotes)
  subst actual'
  have hp := GuardedOutcomeTransport.exact_source pk.region
    (fun ρ hρ ↦ by rw [he]; exact pk.region.lowering ρ hρ)
    sourceDefs F (specContext dim p) (sourceSpec xBasis) none none (.lit 1)
    (hs S pk.source.source) (by
      simpa only [(record_interval xBasis dim p ae).1,(record_interval xBasis dim p ae).2,
        error_zero xBasis dim p ae p.values] using outcome_inputs xBasis dim p F ae hfit)
    (by rw [guards_pin]; intro r hr; cases hr)
  apply (GidneyReadoutOutcomes.definitions xBasis sourceDefs (targetDefs xBasis) F
    (specContext dim p) dim actual).mp
  apply (approxSpecOutcomesOf_none ..).mp
  apply SpecOutcomeInputCongruence.approximate _ _ sourceDefs F (specContext dim p) dim actual
    none (by cases xBasis <;> rfl) (by cases xBasis <;> rfl)
    (by cases xBasis <;> rfl) _ hp
  cases xBasis <;> change ∀ x : Nat, _ → _
  all_goals
    intro x hx
    exact GidneyReadoutSpecs.input_same false sourceDefs F
      ((specContext dim p).withVar "x" (x : ℂ)) dim

theorem public_width (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    (SSAReservation.width .c (generated xBasis dim p ae).target.out).eval p.values ae =
      p.width := by
  rw [output_pin]
  cases xBasis <;> qppm_reduce_resource_syntax <;>
    simp [SSAReservation.width,SSAReservation.destination,ToCirc.recordPitch,
      FormalRV.QParam.ExprBounds.upperBound,nexpr_eval,Layout.values]

theorem public_zero_origin (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    let records := SSAReservation.writes .c p.values ae (generated xBasis dim p ae).target.out
    SSAReservation.Within 0 p.width (records.map (fun r ↦ r-p.recordBase)) ∧
      (records.map (fun r ↦ r-p.recordBase)).map (fun r ↦ p.recordBase+r) = records := by
  have h := SSAReservation.conditions_sound .c _ p.values ae p.recordBase
    (ssa xBasis dim p ae .c)
  rw [public_width] at h
  exact ScopedExecutionAdmission.relative_indices h

/-- The arbitrary-placement interface also retains nonzero source errors. The source's
error and continuity obligations remain explicit, as in the generic compiler theorem. -/
theorem approximate_source (xBasis : Bool) (dim : Nat) (p : Layout) (F : Nat) (ae : ArrEnv)
    (hfit : p.syndrome < dim) (de : DefEnv) (sc : Ctx) (input : SpecBlock) (continuity : SExpr)
    (hs : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim p.values 0 (source xBasis) S →
      SpecErrorResolved.approxSpecTriple input de F sc dim S)
    (hi : GuardedSpecTransport.Inputs de F sc dim input none continuity p.dataEnd
      ((generated xBasis dim p ae).draft.guards p.values)
      (RegionComposition.pool p.syndrome (p.dataEnd+3*p.width)
        (p.dataEnd+3*p.width+(if xBasis then 9 else 0)*p.width)) 0
      ((generated xBasis dim p ae).draft.bounds p.values).junkAmp) :
    ∃ actual : BaseCom dim, Nonempty (Execution xBasis dim p ae actual) ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block none continuity input)
        de F sc dim actual := by
  apply (generated xBasis dim p ae).admitted_approximate_source p.values
    (conditions xBasis dim p ae hfit) p.recordBase (records xBasis dim p ae)
    (origin p) (capacity xBasis p) (admitted xBasis dim p ae) de F sc input none continuity hs
  simpa only [(record_interval xBasis dim p ae).1,(record_interval xBasis dim p ae).2,
    error_zero xBasis dim p ae p.values] using hi

#verify_clean original_quantum
#verify_clean saved_outcomes
#verify_clean public_width
#verify_clean public_zero_origin
#verify_clean approximate_source

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedTransport
