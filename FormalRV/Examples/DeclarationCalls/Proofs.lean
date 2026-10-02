import FormalRV.Examples.DeclarationCalls.Bindings
import FormalRV.Examples.DeclarationCalls.Resources

/-! Actual compiler declaration substitutions checked for every caller environment. Resource
certificates separately check each opaque call's actual invocation and the whole-call profile. -/

namespace FormalRV.Examples.DeclarationCalls

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QEC.Parametric (IdxExpr)

theorem accepted (entry : List String × List IdxExpr × Totals × Totals)
    (member : entry ∈ cases) :
    DeclarationCall.instantiate entry.1 entry.2.1 entry.2.2.1 = some entry.2.2.2 := by
  have all : cases.all (fun e ↦ decide
      (DeclarationCall.instantiate e.1 e.2.1 e.2.2.1 = some e.2.2.2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all entry member)

theorem all_valuations (entry : List String × List IdxExpr × Totals × Totals)
    (member : entry ∈ cases) (env : TranslationValidation.Environment)
    (field : DeclarationCall.Field) :
    env.eval (DeclarationCall.extent entry.2.2.2 field) =
      (CallSubstitution.bind env (entry.1.zip entry.2.1)).eval
        (DeclarationCall.extent entry.2.2.1 field) :=
  DeclarationCall.instantiated_eval env _ _ _ _ (accepted entry member) field

theorem parallel_exact :
    TextResourceAudit.ScheduledMatches Parallel.certificate 6 1000 := by decide +kernel

theorem qubits_limited_exact :
    TextResourceAudit.ScheduledMatches QubitsLimited.certificate 4 2000 := by decide +kernel

theorem bandwidth_limited_exact :
    TextResourceAudit.ScheduledMatches BandwidthLimited.certificate 4 2000 := by decide +kernel

theorem slower_exact :
    TextResourceAudit.ScheduledMatches Slower.certificate 6 2000 := by decide +kernel

theorem parallel_reserved : Parallel.source_services.memory.final.peak = 6 := by decide +kernel

theorem qubits_limited_reserved : QubitsLimited.source_services.memory.final.peak = 4 := by
  decide +kernel

theorem bandwidth_limited_reserved : BandwidthLimited.source_services.memory.final.peak = 4 := by
  decide +kernel

theorem slower_reserved : Slower.source_services.memory.final.peak = 6 := by decide +kernel

/-- Primitive traffic fits six, but the two declared four-unit call profiles do not. -/
theorem full_service_profiles_required :
    (SourceServices.certify 64 Parallel.timing (VerifiedResources.factoryDemand Parallel.factories)
      Parallel.specFields { Parallel.supply with ancillaQubitsPerUs := 6 }
      Parallel.program).isNone = true := by decide +kernel

theorem wrong_arity_refused :
    DeclarationCall.instantiate ["base", "width"] [.lit 3] {} = none := by decide +kernel

theorem duplicate_formals_refused :
    DeclarationCall.instantiate ["base", "base"] [.lit 3, .lit 4] {} = none := by decide +kernel

#verify_clean accepted
#verify_clean all_valuations
#verify_clean parallel_exact
#verify_clean qubits_limited_exact
#verify_clean bandwidth_limited_exact
#verify_clean slower_exact
#verify_clean parallel_reserved
#verify_clean qubits_limited_reserved
#verify_clean bandwidth_limited_reserved
#verify_clean slower_reserved
#verify_clean full_service_profiles_required
#verify_clean wrong_arity_refused
#verify_clean duplicate_formals_refused

end FormalRV.Examples.DeclarationCalls
