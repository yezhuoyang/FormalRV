import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutRows
import FormalRV.QParamSpecPPM.ClosedProductionOutcomes
import FormalRV.QParamSpecPPM.SpecOutcomeInputCongruence

/-! The saved readout probability column follows from the source probability theorem.
Zero compiler discrepancy and an empty external guard set make its additional tolerance
zero. The quantum and outcome columns remain separate source hypotheses. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutOutcomes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open GidneyReadoutProduction GidneyReadoutSpecs ApproximateOutcomes

attribute [local irreducible] generated

theorem definitions (xBasis : Bool) (de de' : DefEnv) (F : Nat) (sc : Ctx) (dim : Nat)
    (actual : BaseCom dim) :
    specOutcomesOf (targetSpec xBasis) de F sc dim actual ↔
      specOutcomesOf (targetSpec xBasis) de' F sc dim actual := by
  cases xBasis <;>
    simp only [targetSpec,mxTarget,mzTarget,Bool.false_eq_true,if_false,if_true,
      specOutcomesOf,underBinders,SProp'.guard,SProp'.holds,specOutcomes,outcomesHolds,
      Assertion.toVec,Ket.toVec,Ket.denote,Writer.denote,Band.wires,SExpr.evalF]

theorem wires (xBasis : Bool) (dim n x F : Nat) :
    ScopedOutcomeTransport.wiresBelow sourceDefs F (boundContext dim n x) (2*n)
      (sourceSpec xBasis).outcomes := by
  cases xBasis
  · intro w hw
    have h : w ∈ Band.wires sourceDefs F (boundContext dim n x)
        (.range .q (.var "cb") (.add (.var "cb") (.var "W"))) := hw
    have h' := BandWireBounds.range _ _ _ _ _ _ h
    simp [boundContext,specContext,Obligation.ctxOfEnv,parameters,Ctx.withVar,
      Ctx.lookupVar,SExpr.evalF,toN,toI] at h'
    rw [two_mul]
    exact_mod_cast h'
  · trivial

theorem inputs (xBasis : Bool) (dim n F : Nat) (ae : ArrEnv) (hfit : 14*n < dim) :
    GuardedOutcomeTransport.Inputs sourceDefs F (specContext dim n) dim (sourceSpec xBasis)
      none none (2*n)
      (RegionComposition.pool (14*n) (5*n) (5*n+(if xBasis then 9 else 0)*n))
      ((generated xBasis dim n ae).draft.guards (parameters n)) 0 := by
  have hi := ExactSourceSpec.inputs_of_spatial (dim := dim) (M := 14*n)
    (lo := 5*n) (hi := 5*n+(if xBasis then 9 else 0)*n)
    (by omega) (by omega) (by cases xBasis <;> simp <;> omega) hfit
    (spatial xBasis dim n F ae)
  unfold ExactSourceSpec.Inputs at hi
  unfold GuardedOutcomeTransport.Inputs
  rw [(source_fields xBasis).1,(source_fields xBasis).2.1]
  rw [(source_fields xBasis).1,(source_fields xBasis).2.1,(source_fields xBasis).2.2] at hi
  change ∀ x : Nat, _ → _ at hi ⊢
  intro x hx hg
  refine ⟨budgetWellFormed_none _ _ _,(hi x hx).2.2.1,?_,wires xBasis dim n x F,?_⟩
  · rw [guards_pin]
    intro r hr
    cases hr
  · simp only [mul_zero,zero_mul,budgetValue_none,le_refl]

theorem saved (xBasis : Bool) (dim n F : Nat) (ae : ArrEnv) (hfit : 14*n < dim)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim (parameters n) 0 (source xBasis) S →
      specOutcomesOf (sourceSpec xBasis) sourceDefs F (specContext dim n) dim S) :
    ∃ actual : BaseCom dim, Nonempty (GidneyReadoutTransport.Execution xBasis dim n ae actual) ∧
      specOutcomesOf (targetSpec xBasis) sourceDefs F (specContext dim n) dim actual := by
  obtain ⟨S,actual,_,hex,_⟩ := GidneyReadoutTransport.correct xBasis dim n ae hfit
  obtain ⟨P,S',J,actual',pk,hd,he⟩ :=
    (generated xBasis dim n ae).execution (parameters n) (conditions xBasis dim n ae hfit)
  have same : actual' = actual := Option.some.inj (hd.symm.trans hex.some.denotes)
  subst actual'
  have hs := GuardedOutcomeTransport.exact_source pk.region
    (fun ρ hρ ↦ by rw [he]; exact pk.region.lowering ρ hρ)
    sourceDefs F (specContext dim n) (sourceSpec xBasis) none none (.lit 1)
    (source_proof S' pk.source.source) (by
      simpa only [(record_interval xBasis dim n ae).1,(record_interval xBasis dim n ae).2,
        error_zero xBasis dim n ae (parameters n)] using inputs xBasis dim n F ae hfit)
    (by rw [guards_pin]; intro r hr; cases hr)
  refine ⟨actual,hex,(approxSpecOutcomesOf_none ..).mp ?_⟩
  apply SpecOutcomeInputCongruence.approximate _ _ sourceDefs F (specContext dim n) dim actual
    none (by cases xBasis <;> rfl) (by cases xBasis <;> rfl)
    (by cases xBasis <;> rfl) _ hs
  cases xBasis <;> change ∀ x : Nat, _ → _
  all_goals
    intro x hx
    first
    | exact input_same false sourceDefs F ((specContext dim n).withVar "x" (x : ℂ)) dim
    | exact input_same true sourceDefs F ((specContext dim n).withVar "x" (x : ℂ)) dim

theorem original_source (xBasis : Bool) (dim n F : Nat) (ae : ArrEnv) (hfit : 14*n < dim)
    (quantum : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim (parameters n) 0 (source xBasis) S →
      specTriple (sourceSpec xBasis) sourceDefs F (specContext dim n) dim S)
    (outcomes : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim (parameters n) 0 (source xBasis) S →
      specOutcomesOf (sourceSpec xBasis) sourceDefs F (specContext dim n) dim S) :
    ∃ actual : BaseCom dim, Nonempty (GidneyReadoutTransport.Execution xBasis dim n ae actual) ∧
      SpecErrorResolved.approxSpecTriple (targetSpec xBasis) (targetDefs xBasis) F
        (specContext dim n) dim actual ∧
      specOutcomesOf (targetSpec xBasis) (targetDefs xBasis) F (specContext dim n) dim actual ∧
      LegacyOperationResources.CountsAt (GidneyReadoutRows.written xBasis).resource
        (GidneyReadoutRows.written xBasis).defs F (specContext dim n)
        (target xBasis) (parameters n) ae ∧
      LegacyOperationResources.ErrorAt (GidneyReadoutRows.written xBasis).resource
        (GidneyReadoutRows.written xBasis).defs F (specContext dim n) 0 := by
  obtain ⟨actual,hex,hq⟩ := GidneyReadoutTransport.original_source xBasis dim n F ae hfit quantum
  obtain ⟨actual',hex',hp⟩ := saved xBasis dim n F ae hfit outcomes
  have same : actual' = actual := Option.some.inj (hex'.some.denotes.symm.trans hex.some.denotes)
  subst actual'
  exact ⟨actual,hex,(GidneyReadoutSpecs.definitions xBasis sourceDefs (targetDefs xBasis) F
    (specContext dim n) dim actual).mp hq,
    (definitions xBasis sourceDefs (targetDefs xBasis) F (specContext dim n) dim actual).mp hp,
    GidneyReadoutRows.row xBasis dim n F ae⟩

#verify_clean definitions
#verify_clean wires
#verify_clean inputs
#verify_clean saved
#verify_clean original_source

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutOutcomes
