import FormalRV.Examples.GE2021Preparation.Trace
import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionAssembly

/-! Localized canonical ownership admission for the exact emitted preparation trace.
This is the pending large proof construction target; no successful export is recorded yet.
Compact execution inputs are proved equal to the parsed file inputs. The shared selection
assembler checks complete instruction blocks; no GE2021-specific lifetime transition is used.
Protocol, historical SSA and complete resource-file admission remain separate obligations.
-/
namespace FormalRV.Examples.GE2021Preparation.Lifetime
open FormalRV.System.SysProg FormalRV.QParamSpecSys LinkedInput TraceData LifetimeSelection
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false
set_option sys.lifetimeSelection.blockSize 32
set_option sys.lifetimeSelection.progressFile
  "compiler/_scratch/resource-review/ge2021-lifetime-selection-stage.txt"

def executionTiming : SysParams := ⟨40, 80, 700, 400, 1500, 12000, 135000, 40⟩
def executionEnv : String → Nat := fun name ↦ if "n" == name then 17 else 0

theorem timing_exact : timing = executionTiming := by decide +kernel

theorem env_exact : program.env = executionEnv := by
  funext name
  change (([("n", 17)].find? (fun entry ↦ entry.1 == name)).map Prod.snd).getD 0 = _
  by_cases equal : ("n" == name) = true <;> simp [List.find?, equal, executionEnv]

theorem selected : Derivation executionTiming executionEnv ops (Lifetimes.initial [])
    ⟨[], 1457, 9801580⟩ := by lifetime_by_selection

theorem canonical : Lifetimes.run timing program.env ops (Lifetimes.initial []) =
    some ⟨[], 1457, 9801580⟩ := by
  rw [timing_exact, env_exact]
  exact closed_run selected rfl

#verify_clean timing_exact
#verify_clean env_exact
#verify_clean selected
#verify_clean canonical
end FormalRV.Examples.GE2021Preparation.Lifetime
