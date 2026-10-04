import FormalRV.Examples.QParamPPM.ZZResourceCertificate
import FormalRV.QParamSpecSys.PoolRealization

/-!
The existing persistent-placement theorem turns the attained ledger peak into an actual
homogeneous physical-slot allocation history. Retained qubits keep their slots and released
slots may be reused. Geometry and implementation of the declared routing latency are external
machine assumptions. Minimality here fixes the emitted allocation/release order.
-/

namespace FormalRV.Examples.QParamPPM.ZZPoolCertificate

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open ZZResourceCertificate VerifiedResources PoolRealization

theorem current_schedule_pool_minimal (capacity : Nat) :
    (∃ incoming : Placement capacity (Lifetimes.initial (dataInputs 18)),
      ∃ outgoing : Placement capacity ledger,
        Realizes timing program.env capacity incoming ops outgoing) ↔ 26 ≤ capacity :=
  certificate_pool_minimal region capacity

theorem twenty_six_slots_suffice :
    ∃ incoming : Placement 26 (Lifetimes.initial (dataInputs 18)),
      ∃ outgoing : Placement 26 ledger, Realizes timing program.env 26 incoming ops outgoing :=
  (current_schedule_pool_minimal 26).mpr (Nat.le_refl 26)

theorem twenty_five_slots_insufficient :
    ¬ ∃ incoming : Placement 25 (Lifetimes.initial (dataInputs 18)),
      ∃ outgoing : Placement 25 ledger, Realizes timing program.env 25 incoming ops outgoing := by
  intro smaller
  have impossible := (current_schedule_pool_minimal 25).mp smaller
  omega

#verify_clean current_schedule_pool_minimal
#verify_clean twenty_six_slots_suffice
#verify_clean twenty_five_slots_insufficient

end FormalRV.Examples.QParamPPM.ZZPoolCertificate
