import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutTransport
import FormalRV.QParamSpecPPM.LegacyOperationResources
import FormalRV.QParamSpecPPM.ResourceInputScope
import FormalRV.QParamSpecPPM.ReservedCostFold

/-! Join the actual legacy operation rows to the readout compiler/spec endpoint. An omitted
bound field is interpreted as an upper bound: conditional frames need not execute. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutRows

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec
open GidneyReadoutProduction GidneyReadoutSpecs
open ResourceExpressions LegacyOperationResources

qppm_operation_contract_def mx from
  "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "mxDescending"
qppm_operation_contract_def mz from
  "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "mzDescending"

def written (xBasis : Bool) : LegacyOperationResources.Contract := if xBasis then mx else mz

theorem body_pin (xBasis : Bool) : (written xBasis).body = target xBasis := by
  cases xBasis <;> rfl

def cost (xBasis : Bool) (n : Nat) : ResourceUsage.Cost :=
  ⟨n*(if xBasis then 7 else 1),n*(if xBasis then 7 else 1),0⟩

theorem reservation (xBasis : Bool) (n : Nat) (ae : ArrEnv) :
    ResourceUsage.reserved (parameters n) ae (target xBasis) = cost xBasis n := by
  rw [ReservedCostFold.reserved_eq]
  cases xBasis <;> qppm_reduce_resource_syntax <;>
    simp [ReservedCostFold.fold,parameters,nexpr_eval,ResourceUsage.Cost.add,cost]

theorem counts_pin (xBasis : Bool) (dim n F : Nat) (ae : ArrEnv) :
    (written xBasis).resource.counts.Value (written xBasis).defs F (specContext dim n)
      (cost xBasis n) := by
  cases xBasis <;>
    simp [Counts.Value,written,mx,mz,cost,specContext,Obligation.ctxOfEnv,parameters,
      Ctx.lookupVar,SExpr.evalF]

theorem bindings (dim n : Nat) (ae : ArrEnv) :
    Bindings ["W"] [] (parameters n) ae (specContext dim n) := by
  constructor
  · intro name hn
    simp only [List.mem_singleton] at hn
    subst name
    simp [specContext,Obligation.ctxOfEnv,parameters,Ctx.lookupVar,nexpr_eval]
  · intro name hn
    cases hn

theorem row (xBasis : Bool) (dim n F : Nat) (ae : ArrEnv) :
    CountsAt (written xBasis).resource (written xBasis).defs F (specContext dim n)
      (target xBasis) (parameters n) ae ∧
    ErrorAt (written xBasis).resource (written xBasis).defs F (specContext dim n) 0 := by
  obtain ⟨hm,hf,ht,he⟩ := counts_pin xBasis dim n F ae
  refine ⟨⟨?_,cost xBasis n,hm,hf,ht,?_⟩,?_⟩
  · cases xBasis <;> rfl
  · have hb : (written xBasis).resource.bound = none := by cases xBasis <;> rfl
    rw [hb,reservation]
    exact ResourceUsage.Cost.le_refl _
  · simp [ErrorAt,he]

theorem source_spec (xBasis : Bool) (dim n F : Nat) (ae : ArrEnv) (hfit : 14*n < dim)
    (source_proof : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt [] 8 ae dim (parameters n) 0 (source xBasis) S →
      SpecErrorResolved.approxSpecTriple (sourceSpec xBasis) sourceDefs F
        (specContext dim n) dim S) :
    ∃ actual : BaseCom dim, Nonempty (GidneyReadoutTransport.Execution xBasis dim n ae actual) ∧
      SpecErrorResolved.approxSpecTriple (targetSpec xBasis) (targetDefs xBasis) F
        (specContext dim n) dim actual ∧
      CountsAt (written xBasis).resource (written xBasis).defs F (specContext dim n)
        (target xBasis) (parameters n) ae ∧
      ErrorAt (written xBasis).resource (written xBasis).defs F (specContext dim n) 0 := by
  obtain ⟨actual,hex,hs⟩ := GidneyReadoutTransport.source_spec xBasis dim n F ae hfit source_proof
  exact ⟨actual,hex,(definitions xBasis sourceDefs (targetDefs xBasis) F
    (specContext dim n) dim actual).mp hs,row xBasis dim n F ae⟩

#verify_clean body_pin
#verify_clean reservation
#verify_clean counts_pin
#verify_clean bindings
#verify_clean row
#verify_clean source_spec

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutRows
