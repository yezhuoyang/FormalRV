import FormalRV.QParamSpecSys.DeclaredLowerBounds

/-! Completion of the actual optimized distance-25 component. This is the source
deadline part of admission, not its complete resource certificate or a paper proof.
The small timing and budget tables are proved equal to the actual parsed text. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25Completion
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

sys_def_shared program from
  "FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25Fast/one.sysprog"
sys_nat fuel := 1 + program.body.nodes + (program.gadgets.map (fun g ↦ g.body.nodes)).sum
sys_contract_fields fields "spec" from
  "FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25Fast/one.sysprog"

def timing : SysParams := ⟨25, 50, 550, 250, 1000, 10000, 150000, 25⟩
def budget : AuthoredResourceSpec.Budget := ⟨1352, 212175⟩

theorem timing_declared : HeaderTiming.read program.header = some timing := by decide +kernel
theorem budget_declared : AuthoredResourceSpec.readBudget fields = some budget := by decide +kernel

def completion : SourceCompletion.Certificate timing fields program budget.runtimeNs where
  fuel := fuel
  accepted := by completion_by_parts

/-- The parsed machine and program deadline bound every source completion event. -/
theorem declared_completion :
    HeaderTiming.read program.header = some timing ∧
    AuthoredResourceSpec.readBudget fields = some budget ∧
    ∀ finish, SourceCompletion.Event timing program.gadgets program.witness [] 0
      program.body finish → finish ≤ budget.runtimeNs :=
  ⟨timing_declared, budget_declared, fun _ event ↦ completion.all_events_finish event⟩

#verify_clean timing_declared
#verify_clean budget_declared
#verify_clean completion
#verify_clean declared_completion
end FormalRV.Audit.SystemPaperInputs.Surface25Completion
