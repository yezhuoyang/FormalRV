import FormalRV.Examples.GE2021Round.RepetitionCallerMemory
import FormalRV.Examples.GE2021Round.RepetitionReservations
import FormalRV.Examples.GE2021Round.RepetitionFile
import FormalRV.QParamSpecSys.SourceAssembly.SourceAdmissionAssembly

/-! Opaque caller admission for the exact parametric file, with all six service capacities,
returned private storage, and the authored memory budget. -/
namespace FormalRV.Examples.GE2021Round.RepetitionAdmission
open FormalRV.System.SysProg QParamSpecSys Resource
open RepetitionSource (file)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

noncomputable def memory (n : Nat) := SourceAdmissionAssembly.copyMemoryActions
  (RepetitionCallerMemory.memory n) (RepetitionBlocks.caller n).actions
    (RepetitionSummary.caller_actions n).symm

theorem peak (n : Nat) (positive : 0 < n) : (memory n).final.peak = 1358 :=
  RepetitionCallerMemory.memory_peak n positive

noncomputable def admission (n : Nat) (positive : 0 < n) : SourceServices.Certificate timing
    (VerifiedResources.factoryDemand []) (RepetitionInput.fields n) supply (file n) :=
  SourceAdmissionAssembly.ofPeak timing (VerifiedResources.factoryDemand [])
    (RepetitionInput.fields n) supply (file n) (RepetitionBlocks.caller n)
    (RepetitionSource.declarations n) (RepetitionReservations.admitted n positive)
    RepetitionFile.totals rfl rfl ⟨1358, RepetitionServices.finish n⟩
    (RepetitionBounds.written_budget n) (memory n) 1358 (peak n positive)
    (by decide +kernel) (Nat.le_refl _)

theorem no_private_returns (n : Nat) (positive : 0 < n) :
    (admission n positive).memory.final.outside.live.map Lifetimes.Lease.key =
      RepetitionSummary.inputs := RepetitionCallerMemory.returned_keys n

#verify_clean memory
#verify_clean peak
#verify_clean admission
#verify_clean no_private_returns
end FormalRV.Examples.GE2021Round.RepetitionAdmission
