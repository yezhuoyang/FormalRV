import FormalRV.QParamSpecSys.Machine.DistanceScaling
import FormalRV.Audit.GidneyEkera2021Fixed.Resource.Runtime.HierarchicalRuntime

/-!
# GidneyEkera2021Fixed: every machine prices its distance-dependent times at `d = 31`

The study runs GE2021's program at `d = 31`. GE2021's machine of record is the title machine at
`d₀ = 27` (`GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_title.machine`). By the rule of
`FormalRV.QParamSpecSys.DistanceScaling`, a decode takes `⌈10 µs·(31/27)³⌉ = 15.136 µs`, a tile's
decoder input is `31² − 1 = 960` bits per µs, and every GE2021 factory, distilled in the data code
(a CCZ time of `5d` cycles), takes `135 µs·31/27 = 155 µs`. The theorems below hold of every machine
the study compiles on (step 1, steps 2 to 4b and the point of record) and of the layer services the
runtime hierarchy prices. CI elaborates this module directly (`lake env lean`), because lake does
not track the machine files it reads.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021Fixed.DistanceLaw

open FormalRV.QParamSpecSys FormalRV.Resource.Runtime
open FormalRV.Audit.GidneyEkera2021Fixed.HierarchicalRuntime

machine_times ge2021 from "FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_title.machine"
machine_times pointOfRecord
  from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Inputs/GE2021Fixed.machine"
machine_times step1 from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Sensitivity/ge2021_point_d31/GE2021Fixed.machine"
machine_times step2 from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/Steps/2_w33_s512/step.machine"
machine_times step3 from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/Steps/3_w33_s512_rl/step.machine"
machine_times step4a from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/Steps/4a_w33_s256_b240/step.machine"
machine_times step4b from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/Steps/4b_w33_s256_b240f36/step.machine"

/-- GE2021 at `d₀ = 27`, the study at `d = 31`; every GE2021 factory distils its state. -/
def law : DistanceLaw := { d₀ := 27, d := 31 }

/-- GE2021's own times, and the study's at `d = 31`. -/
theorem times :
    ge2021.decoderLatencyNs = 10000 ∧ ge2021.magicStateLatencyNs = 135000 ∧
      pointOfRecord.decoderLatencyNs = 15136 ∧ pointOfRecord.magicStateLatencyNs = 155000 := by
  decide

/-- The rule refuses the paper's own machine at the study's distance: keeping the paper's times
is not an admissible machine here. -/
theorem paper_times_refused : ¬ law.Holds ge2021 ge2021 := by
  decide

/-- Every machine the study compiles on follows the rule. -/
theorem every_machine_scaled :
    ∀ m ∈ [step1, step2, step3, step4a, step4b, pointOfRecord], law.Holds ge2021 m := by
  decide

/-- The layer services charge the point of record's times: the program's carry Toffoli and the
PPM program's reaction wait one decode, a joint measurement takes `d` cycles of 1 µs, a rotation's T
step is a joint measurement, a readout and a decode, and every state is ready one factory cycle
after its request. -/
theorem services_priced :
    progServices.services.map Service.ticks = [0, pointOfRecord.decoderLatencyNs, 15500] ∧
      qppmServices.services.map Service.ticks =
        [0, law.d * 1000, 1000, pointOfRecord.decoderLatencyNs, pointOfRecord.magicStateLatencyNs,
          pointOfRecord.magicStateLatencyNs, 0, law.d * 1000 + 1000 +
          pointOfRecord.decoderLatencyNs] ∧
      qecServices.services.map Service.ticks =
        [0, 1000, 1000, pointOfRecord.decoderLatencyNs, pointOfRecord.magicStateLatencyNs] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end FormalRV.Audit.GidneyEkera2021Fixed.DistanceLaw
