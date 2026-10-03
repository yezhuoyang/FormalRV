import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedTransport

/-! The saved operation rows are independent of the data stride and placement offsets.
The final endpoint joins both parsed semantic columns and both resource obligations to
one admitted execution, using only the original source semantic proofs. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedRows

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open GidneyReadoutLayout GidneyReadoutPlacedSpecs GidneyReadoutPlacedTransport
open GidneyReadoutProduction (source target)
open GidneyReadoutSpecs (sourceSpec targetSpec targetDefs sourceDefs)
open GidneyReadoutRows (written cost)
open ResourceExpressions LegacyOperationResources

theorem reservation (xBasis : Bool) (p : Layout) (ae : ArrEnv) :
    ResourceUsage.reserved p.values ae (target xBasis) = cost xBasis p.width := by
  rw [ReservedCostFold.reserved_eq]
  cases xBasis <;> qppm_reduce_resource_syntax <;>
    simp [ReservedCostFold.fold,Layout.values,nexpr_eval,ResourceUsage.Cost.add,cost]

theorem counts_pin (xBasis : Bool) (dim : Nat) (p : Layout) (F : Nat) :
    (written xBasis).resource.counts.Value (written xBasis).defs F (specContext dim p)
      (cost xBasis p.width) := by
  cases xBasis <;>
    simp [Counts.Value,written,GidneyReadoutRows.mx,GidneyReadoutRows.mz,cost,
      specContext,Obligation.ctxOfEnv,Layout.values,Ctx.lookupVar,SExpr.evalF]

theorem row (xBasis : Bool) (dim : Nat) (p : Layout) (F : Nat) (ae : ArrEnv) :
    CountsAt (written xBasis).resource (written xBasis).defs F (specContext dim p)
      (target xBasis) p.values ae ∧
    ErrorAt (written xBasis).resource (written xBasis).defs F (specContext dim p) 0 := by
  obtain ⟨hm,hf,ht,he⟩ := counts_pin xBasis dim p F
  refine ⟨⟨?_,cost xBasis p.width,hm,hf,ht,?_⟩,?_⟩
  · cases xBasis <;> rfl
  · have hb : (written xBasis).resource.bound = none := by cases xBasis <;> rfl
    rw [hb,reservation]
    exact ResourceUsage.Cost.le_refl _
  · simp [ErrorAt,he]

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
  obtain ⟨actual,hex,hq⟩ := original_quantum xBasis dim p F ae hfit quantum
  exact ⟨actual,hex,hq,saved_outcomes xBasis dim p F ae hfit actual hex.some outcomes,
    row xBasis dim p F ae⟩

#verify_clean reservation
#verify_clean counts_pin
#verify_clean row
#verify_clean original_source

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutPlacedRows
