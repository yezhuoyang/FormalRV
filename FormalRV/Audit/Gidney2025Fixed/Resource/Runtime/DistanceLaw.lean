import FormalRV.QParamSpecSys.Machine.DistanceScaling
import FormalRV.Audit.Gidney2025Fixed.Resource.Runtime.HierarchicalRuntime

/-!
# Gidney2025Fixed: every machine prices its distance-dependent times at `d = 27`

The study runs Gidney 2025's program at hot distance `d = 27`. The Gidney2025 audit's strict-point
machine has the paper's times at `d₀ = 25`
(`Gidney2025/Resource/Inputs/Strict_q1054k_shares/local_q1054k.machine`). By the rule of
`FormalRV.QParamSpecSys.DistanceScaling`, a decode takes `⌈10 µs·(27/25)³⌉ = 12.598 µs`, its input
is `27² − 1 = 728` bits per µs, and the CCZ and AutoCCZ factories, six lattice-surgery periods of
`d` rounds, take `150 µs·27/25 = 162 µs`. The `|T>` factory cultivates its state in a code of its
own distance (`d = 15`, arXiv:2409.17595) and keeps its 23 µs. The theorems below hold of every
machine the study compiles on (step 1, the point of record and the prime-lane program's) and of the
layer services the runtime hierarchy prices. CI elaborates this module directly (`lake env lean`),
because lake does not track the machine files it reads.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025Fixed.DistanceLaw

open FormalRV.QParamSpecSys FormalRV.Resource.Runtime
open FormalRV.Audit.Gidney2025Fixed.HierarchicalRuntime

machine_times gidney2025
  from "FormalRV/Audit/Gidney2025/Resource/Inputs/Strict_q1054k_shares/local_q1054k.machine"
machine_times pointOfRecord
  from "FormalRV/Audit/Gidney2025Fixed/Resource/Inputs/Gidney2025Fixed.machine"
machine_times step1 from "FormalRV/Audit/Gidney2025Fixed/Resource/Reports/Steps/1_s8_d27/step.machine"
machine_times lanes from "FormalRV/Audit/Gidney2025Fixed/Resource/Inputs/Gidney2025FixedLanes.machine"

/-- Gidney 2025 at `d₀ = 25`, the study at `d = 27`; the `|T>` factory (`spec factory`)
cultivates its state. -/
def law : DistanceLaw := { d₀ := 25, d := 27, cultivated := ["factory"] }

/-- Gidney 2025's own times, and the study's at `d = 27`. -/
theorem times :
    gidney2025.decoderLatencyNs = 10000 ∧ gidney2025.latencyModel = some (10000, 624) ∧
      gidney2025.magicStateLatencyNs = 150000 ∧
      pointOfRecord.decoderLatencyNs = 12598 ∧ pointOfRecord.latencyModel = some (12598, 728) ∧
      pointOfRecord.magicStateLatencyNs = 162000 ∧
      pointOfRecord.factoryLatencies =
        [("factory", 23000), ("factory_ccz", 162000), ("factory_autoccz", 162000)] := by
  decide

/-- The rule refuses the paper's own machine at the study's distance: keeping the paper's times
is not an admissible machine here. -/
theorem paper_times_refused : ¬ law.Holds gidney2025 gidney2025 := by
  decide

/-- Every machine the study compiles on follows the rule. -/
theorem every_machine_scaled : ∀ m ∈ [step1, pointOfRecord, lanes], law.Holds gidney2025 m := by
  decide

/-- The layer services charge the point of record's times: a lattice-surgery period of `d` µs, a
joint measurement of `d` cycles, the reaction one decode, a rotation's T step a joint measurement, a
readout and a decode, and a CCZ-type state the CCZ factory's time (the `|T>` state too, above its
cultivation time). -/
theorem services_priced :
    progServices.tickNs = 1000 ∧ progServices.services.map Service.ticks = [0, law.d] ∧
      qppmServices.services.map Service.ticks =
        [0, law.d * 1000, 1000, pointOfRecord.decoderLatencyNs, pointOfRecord.magicStateLatencyNs,
          pointOfRecord.magicStateLatencyNs, 0, law.d * 1000 + 1000 +
          pointOfRecord.decoderLatencyNs] ∧
      qecServices.services.map Service.ticks =
        [0, 1000, 1000, pointOfRecord.decoderLatencyNs, pointOfRecord.magicStateLatencyNs] := by
  refine ⟨by norm_num [progServices], ?_, ?_, ?_⟩ <;> decide

end FormalRV.Audit.Gidney2025Fixed.DistanceLaw
