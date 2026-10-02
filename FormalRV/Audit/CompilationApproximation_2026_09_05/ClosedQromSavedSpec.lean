import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromSemantics
import FormalRV.Audit.CompilationApproximation_2026_09_05.RestoredLookupSpecs
import FormalRV.QParamSpecPPM.ClosedProductionExactSpec

/-! The actual saved non-base lookup quantum row follows from its source quantum theorem.
All compiler conditions and source/target wire-locality checks are discharged here. The
depth is one; width, table entries, and the source amplitude family remain arbitrary. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromSavedSpec

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec (errorValue)
open ClosedQromGenerated RestoredLookupSpecs

theorem guards (dim W : Nat) (ae : ArrEnv) :
    (generated dim W ae).draft.guards (parameters W) = [W+3] := by
  qppm_expose_compiler_syntax
  simp [parameters, nexpr_eval]

def pre : Assertion := segmentSource.assumes.getD default
def post : Assertion := segmentSource.ensures.getD default

def specContext (dim W : Nat) (ae : ArrEnv) : Ctx :=
  { Obligation.ctxOfEnv dim (("d", 1) :: parameters W) with
    arrs := ae.map (fun (name, values) ↦ (name, fun j ↦ (values j : ℂ))) }

def boundContext (dim W : Nat) (ae : ArrEnv) (y u : Nat) (amplitude : Nat → ℂ) : Ctx :=
  { ((specContext dim W ae).withVar "y" (y : ℂ)).withVar "u" (u : ℂ) with
    amps := [("α", amplitude)] }

theorem same_wires (de : DefEnv) (fuel : Nat) (c : Ctx) :
    Assertion.wires de fuel c pre = Assertion.wires de fuel c post := rfl

theorem wires_below (dim W fuel y u : Nat) (ae : ArrEnv) (amplitude : Nat → ℂ) :
    ∀ w ∈ Assertion.wires sourceDefs fuel (boundContext dim W ae y u amplitude) pre, w < W+3 := by
  intro w hw
  simp [pre, segmentSource, Assertion.wires, Ket.wires, Writer.wires, Band.wires,
    boundContext, specContext, Obligation.ctxOfEnv, parameters, Ctx.withVar, Ctx.lookupVar,
    SExpr.evalF, toN, toI, List.range_succ] at hw
  rcases hw with hw | hw | hw | hw
  · omega
  · obtain ⟨i, hi, rfl⟩ := hw
    omega
  · omega
  · omega

theorem spatial (dim W fuel : Nat) (ae : ArrEnv) :
    ExactSourceSpec.SpatialInputs sourceDefs fuel (specContext dim W ae) segmentSource none
      (W+4) [W+3] 0 := by
  unfold ExactSourceSpec.SpatialInputs
  change ∀ y : Nat, _ → ∀ u : Nat, _ → ∀ amplitude : Nat → ℂ, _
  intro y hy u hu amplitude
  change ErrorDefinitions.wellFormed sourceDefs fuel (boundContext dim W ae y u amplitude)
      { post with err := none } ∧
    errorValue sourceDefs fuel (boundContext dim W ae y u amplitude) post = 0 ∧
    0 ≤ errorValue sourceDefs fuel (boundContext dim W ae y u amplitude) { post with err := none } ∧
    (∀ w ∈ Assertion.wires sourceDefs fuel (boundContext dim W ae y u amplitude) pre, w < W+4) ∧
    PostconditionLocality.postWiresBelow sourceDefs fuel
      (boundContext dim W ae y u amplitude) (W+4) post ∧
    GuardErasedSpec.Avoids sourceDefs fuel (boundContext dim W ae y u amplitude) [W+3] post
  have hw := wires_below dim W fuel y u ae amplitude
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · apply ErrorDefinitions.wellFormed_of_old
    norm_num [ApproximateSpec.errorWellFormed, ApproximateSpec.errorArraysBound,
      ApproximateSpec.errorInputsSupplied, errorValue]
  · simp [errorValue]
  · intro w hmem
    exact (hw w hmem).trans (by omega)
  · change ∀ w ∈ Assertion.wires sourceDefs fuel (boundContext dim W ae y u amplitude) post,
      w < W+4
    rw [← same_wires]
    intro w hmem
    exact (hw w hmem).trans (by omega)
  · change ∀ r ∈ [W+3], r ∉ Assertion.wires sourceDefs fuel
      (boundContext dim W ae y u amplitude) post
    rw [← same_wires]
    intro r hr hmem
    have same : r = W+3 := List.mem_singleton.mp hr
    have hlt := hw r hmem
    omega

attribute [local irreducible] generated draft

theorem saved_quantum (dim W fuel : Nat) (ae : ArrEnv) (hW : 0 < W)
    (hfit : W+4+500*(W+1) < dim)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt (context dim W ae).gs 32 ae dim (parameters W) 0 source S →
        SpecErrorResolved.approxSpecTriple segmentSource sourceDefs fuel
          (specContext dim W ae) dim S) :
    ∃ actual : BaseCom dim,
      ClosedBranchInterpretation.denote (context dim W ae).policy
        [ClosedQromData.lookup_target] (context dim W ae).tf ae dim
        (context dim W ae).ab (context dim W ae).mb (context dim W ae).ma
        (parameters W) target = some actual ∧
      SpecErrorResolved.approxSpecTriple segmentTarget segmentTarget_defs fuel
        (specContext dim W ae) dim actual := by
  obtain ⟨S, actual, hs, ha, ht⟩ := (generated dim W ae).spatial_exact_source
    (parameters W) (conditions dim W ae hW hfit) sourceDefs fuel (specContext dim W ae)
    segmentSource none source_proof (by
      simpa only [compiler_error, guards, context] using spatial dim W fuel ae)
  refine ⟨actual, ha, ?_⟩
  rw [definitions.1, segment_row]
  exact ht

/-- Accept the original QParam quantum column directly. The existing zero-error bridge
converts it to the comparison-state interface; no target or approximation premise is added. -/
theorem saved_quantum_of_source (dim W fuel : Nat) (ae : ArrEnv) (hW : 0 < W)
    (hfit : W+4+500*(W+1) < dim)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt (context dim W ae).gs 32 ae dim (parameters W) 0 source S →
        specTriple segmentSource sourceDefs fuel (specContext dim W ae) dim S) :
    ∃ actual : BaseCom dim,
      ClosedBranchInterpretation.denote (context dim W ae).policy
        [ClosedQromData.lookup_target] (context dim W ae).tf ae dim
        (context dim W ae).ab (context dim W ae).mb (context dim W ae).ma
        (parameters W) target = some actual ∧
      SpecErrorResolved.approxSpecTriple segmentTarget segmentTarget_defs fuel
        (specContext dim W ae) dim actual := by
  have hno : ∀ p, segmentSource.ensures = some p → p.err = none := by
    intro p hp
    have he : p = post := Option.some.inj
      (hp.symm.trans (show segmentSource.ensures = some post from rfl))
    rw [he]
    rfl
  obtain ⟨S, actual, hs, ha, ht⟩ := (generated dim W ae).spatial_original_source
    (parameters W) (conditions dim W ae hW hfit) sourceDefs fuel (specContext dim W ae)
    segmentSource none hno source_proof (by
      simpa only [compiler_error, guards, context] using spatial dim W fuel ae)
  refine ⟨actual, ha, ?_⟩
  rw [definitions.1, segment_row]
  exact ht

#verify_clean guards
#verify_clean same_wires
#verify_clean wires_below
#verify_clean spatial
#verify_clean saved_quantum
#verify_clean saved_quantum_of_source

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromSavedSpec
