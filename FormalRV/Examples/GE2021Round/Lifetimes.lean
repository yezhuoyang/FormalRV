import FormalRV.Examples.GE2021Round.Trace

/-! Saved phase of the canonical certificate for the fixed distance-27 extraction leaf.
The source call remains intact. This local unit is not the complete paper program. -/
namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.lifetimeSelection.progressFile "compiler/_scratch/resource-review/ge2021-round-local-lifetimes.txt"

theorem selected_lifetime : LifetimeSelection.Derivation timing program.env ops
    (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) ledger := by
  -- Check the parsed inputs once before the local checker resets its reduction cache.
  change LifetimeSelection.Derivation ⟨40, 80, 700, 400, 1500, 12000, 135000, 40⟩
    (fun _ ↦ 0) ops (Lifetimes.initial (VerifiedResources.dataInputs 729)) ledger
  lifetime_by_selection

theorem lifetime_checked : Lifetimes.run timing program.env ops
    (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) = some ledger :=
  LifetimeSelectionReturn.data_run selected_lifetime (by decide +kernel) (by decide +kernel)

#verify_clean selected_lifetime
#verify_clean lifetime_checked

end FormalRV.Examples.GE2021Round.Resource
