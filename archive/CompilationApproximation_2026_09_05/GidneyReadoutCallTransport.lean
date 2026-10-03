import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCalls
import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedRows

/-! Reuse the original source-spec theorem at the retained call. Quantum, outcome,
resource and VM conclusions concern the same actual saved-call execution. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallTransport

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open GidneyReadoutCalls GidneyReadoutCallData
open GidneyReadoutLayout (Layout capacity)
open GidneyReadoutPlacedSpecs (specContext)
open GidneyReadoutProduction (source target)
open GidneyReadoutSpecs (sourceSpec targetSpec targetDefs sourceDefs)
open GidneyReadoutRows (written cost)
open LegacyOperationResources

attribute [local irreducible] GidneyReadoutCalls.generated GidneyReadoutLayout.generated

abbrev Execution (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) (actual : BaseCom dim) :=
  ClosedProductionFrontend.AdmittedExecution (generated xBasis dim p ae) p.values
    (capacity xBasis p) actual

theorem denotes_body (xBasis : Bool) (dim : Nat) (ae : ArrEnv)
    (ab mb ma : GExpr) (env : VarEnv) :
    ClosedBranchInterpretation.denote Synthesis.truncate [savedG xBasis] 128 ae dim
      ab mb ma env (savedCall xBasis) =
    ClosedBranchInterpretation.denote Synthesis.truncate [] 128 ae dim
      ab mb ma env (target xBasis) := by
  have hg : Synthesis.resolveGadgets Synthesis.truncate [savedG xBasis] =
      some [savedG xBasis] := by cases xBasis <;> qppm_kernel_rfl
  have hc : Synthesis.resolve Synthesis.truncate (savedCall xBasis) =
      some (savedCall xBasis) := by cases xBasis <;> qppm_kernel_rfl
  have hb : Synthesis.resolve Synthesis.truncate (target xBasis) =
      some (target xBasis) := by cases xBasis <;> qppm_kernel_rfl
  have he : Synthesis.resolveGadgets Synthesis.truncate [] = some [] := rfl
  simp only [ClosedBranchInterpretation.denote,hg,hc,hb,he,
    Option.bind_eq_bind,Option.bind_some]
  unfold ClosedBranchInterpretation.denoteExact
  rw [saved_scope]

def execution_of_body (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (actual : BaseCom dim) (h : GidneyReadoutPlacedTransport.Execution xBasis dim p ae actual) :
    Execution xBasis dim p ae actual where
  circuit := h.circuit
  denotes := (denotes_body xBasis dim ae _ _ _ _).trans h.denotes
  allocation := by
    simpa only [output_pin, GidneyReadoutLayout.output_pin] using h.allocation
  interpretation := h.interpretation
  records := h.records
  physicalCapacity := h.physicalCapacity
  vm := by simpa only [output_pin, GidneyReadoutLayout.output_pin] using h.vm

theorem original_source (xBasis : Bool) (dim : Nat) (p : Layout) (F : Nat) (ae : ArrEnv)
    (hfit : p.syndrome < dim)
    (quantum : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim p.values 0 (source xBasis) S →
      specTriple (sourceSpec xBasis) sourceDefs F (specContext dim p) dim S)
    (outcomes : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim p.values 0 (source xBasis) S →
      specOutcomesOf (sourceSpec xBasis) sourceDefs F (specContext dim p) dim S) :
    ∃ actual : BaseCom dim, Nonempty (Execution xBasis dim p ae actual) ∧
      SpecErrorResolved.approxSpecTriple (targetSpec xBasis) (targetDefs xBasis) F
        (specContext dim p) dim actual ∧
      specOutcomesOf (targetSpec xBasis) (targetDefs xBasis) F (specContext dim p) dim actual ∧
      CountsAt (written xBasis).resource (written xBasis).defs F (specContext dim p)
        (target xBasis) p.values ae ∧
      ErrorAt (written xBasis).resource (written xBasis).defs F (specContext dim p) 0 := by
  obtain ⟨actual,hex,hq,ho,hr⟩ :=
    GidneyReadoutPlacedRows.original_source xBasis dim p F ae hfit quantum outcomes
  exact ⟨actual,⟨execution_of_body xBasis dim p ae actual hex.some⟩,hq,ho,hr⟩

/-- No error annotation is discarded when an approximately proved source body is called. -/
theorem approximate_source (xBasis : Bool) (dim : Nat) (p : Layout) (F : Nat) (ae : ArrEnv)
    (hfit : p.syndrome < dim) (de : DefEnv) (sc : Ctx) (input : SpecBlock) (continuity : SExpr)
    (hs : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim p.values 0 (source xBasis) S →
      SpecErrorResolved.approxSpecTriple input de F sc dim S)
    (hi : GuardedSpecTransport.Inputs de F sc dim input none continuity p.dataEnd
      ((GidneyReadoutLayout.generated xBasis dim p ae).draft.guards p.values)
      (RegionComposition.pool p.syndrome (p.dataEnd+3*p.width)
        (p.dataEnd+3*p.width+(if xBasis then 9 else 0)*p.width)) 0
      ((GidneyReadoutLayout.generated xBasis dim p ae).draft.bounds p.values).junkAmp) :
    ∃ actual : BaseCom dim, Nonempty (Execution xBasis dim p ae actual) ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block none continuity input)
        de F sc dim actual := by
  obtain ⟨actual,hex,hq⟩ := GidneyReadoutPlacedTransport.approximate_source
    xBasis dim p F ae hfit de sc input continuity hs hi
  exact ⟨actual,⟨execution_of_body xBasis dim p ae actual hex.some⟩,hq⟩

#verify_clean denotes_body
#verify_clean execution_of_body
#verify_clean original_source
#verify_clean approximate_source

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallTransport
