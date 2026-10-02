import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupWholeProgram
import FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveQromSavedRows

/-! The saved operation row uses the same parameter binding as the whole-program quantum
proof. This reuses the recursive resource capsule and proves no additional SSA assertion. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupProgramResources

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts LookupCallerData
open QromParsedSpatial (specContext values)
open ResourceExpressions ResourceUsage LookupRetainedResources RecursiveQromClients

theorem bindings (dim : Nat) (p : Parameters) (ae : ArrEnv) :
    Bindings ["d","W"] [] (values (rootParameters p)) ae
      (specContext dim (rootParameters p) ae) := by
  constructor
  · intro name hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl <;>
      simp [specContext,Obligation.ctxOfEnv,values,Ctx.lookupVar,nexpr_eval]
  · intro name hn
    cases hn

theorem saved_row (dim F : Nat) (p : Parameters) (ae : ArrEnv) :
    RetainedOperationCertificate program.resource program.file.gadgets program.defs F
      (values (rootParameters p)) ae (specContext dim (rootParameters p) ae) program.body
      ((⟨0,1,0⟩ : ResourceUsage.Cost).add
        (lookupCapsule.bound (value p.depth) (value p.width))) := by
  simpa only [values,rootParameters,LookupCallerData.segment,nexpr_eval] using
    RecursiveQromSavedRows.lookup_program F (values (rootParameters p)) ae
      (specContext dim (rootParameters p) ae) (bindings dim p ae)

#verify_clean bindings
#verify_clean saved_row

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupProgramResources
