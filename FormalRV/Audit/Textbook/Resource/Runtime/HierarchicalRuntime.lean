import FormalRV.Resource.Runtime.WrittenSpec
import FormalRV.Audit.GidneyEkera2021.Resource.Runtime.HierarchicalRuntime

/-!
# Textbook: the written runtime specifications of the hierarchy

The textbook program (`FormalRV/Examples/Shor/Shor.prog`: controlled modular multiplications by
ripple-carry additions, then the inverse Fourier transform) on Gidney–Ekerå's architecture. Each
stage's assumptions (`Resource/Runtime/Textbook.<stage>.services`: a tick and the duration of
every primitive of the layer, nothing else) and written bound (`Textbook.<stage>.runtime`) are
read as Lean terms. The services are GE2021's: a Toffoli of an addition takes one 10-µs reaction
at the program layer, and the PPM and QEC services are GE2021's own files with their label
changed, so every gap to GE2021's rows is the algorithm's. The bound's meaning is
`FormalRV.Resource.Runtime.longestPath`: the longest path of the stage's dependency graph at the
input, every primitive priced by the services, is at most the bound. Whether the complete stage
satisfies it is checked by the checker of record on a certificate of the exact stage
(`export_hierarchy --hrs check`, report in `Resource/Reports/HierarchicalRuntime/`), not by the
kernel. This module pins the assumptions and the exact arithmetic of the table.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Textbook.HierarchicalRuntime

open FormalRV.Resource.Runtime

namespace GE
export FormalRV.Audit.GidneyEkera2021.HierarchicalRuntime
  (qppmServices qecServices progBound qppmBound qecBound systemNs)
end GE

runtime_services progServices from "FormalRV/Audit/Textbook/Resource/Runtime/Textbook.prog.services"
runtime_bound progBound from "FormalRV/Audit/Textbook/Resource/Runtime/Textbook.prog.runtime"
runtime_services qppmServices from "FormalRV/Audit/Textbook/Resource/Runtime/Textbook.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/Textbook/Resource/Runtime/Textbook.qppm.runtime"
runtime_services qecServices from "FormalRV/Audit/Textbook/Resource/Runtime/Textbook.qec.services"
runtime_bound qecBound from "FormalRV/Audit/Textbook/Resource/Runtime/Textbook.qec.runtime"

/-- Full QParam program: 500-ns ticks; a Toffoli takes 10 µs, GE2021's price of a carry Toffoli;
every other operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 500 ∧ progServices.services.map Service.ticks = [0, 20] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM and QEC programs: GE2021's services, tick for tick (joint measurement 27 µs, single
measurement 1 µs, reaction 10 µs, CCZ and T preparations 135 µs, Y preparation 0, a rotation's
T step 38 µs; a syndrome or readout round 1 µs, a decode 10 µs, a magic state 135 µs), with no
limits: the comparison with GE2021 changes the algorithm and nothing else. -/
theorem services_are_ge2021 :
    qppmServices.tickNs = GE.qppmServices.tickNs ∧ qppmServices.services =
    GE.qppmServices.services ∧ qppmServices.factory = GE.qppmServices.factory ∧
      qecServices.tickNs = GE.qecServices.tickNs ∧ qecServices.services = GE.qecServices.services ∧
      qecServices.factory = GE.qecServices.factory := by
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl⟩ <;>
    norm_num [qppmServices, qecServices, GE.qppmServices, GE.qecServices]

/-- The System row: the listing's written program deadline on `register_tiles.machine`,
validated by the VM in strict mode
(`Audit/Textbook/Resource/Reports/HierarchicalRuntime/Textbook.system.json`). -/
def systemNs : ℚ := 337028142051340311

/-- The written program bound, exactly (ns): the longest path of the complete stage at the RSA-2048
input, checked by the checker of record
(`Audit/Textbook/Resource/Reports/HierarchicalRuntime/Textbook.prog.json`): 183.127 days. -/
theorem prog_bound : progBound = 15822177361920000 ∧
    progBound / (86400 * 10 ^ 9) = 14306801 / 78125 := by
  constructor <;> norm_num [progBound]

/-- The written PPM bound, exactly (ns): the longest path of the complete stage, checked by the
checker of record (`Audit/Textbook/Resource/Reports/HierarchicalRuntime/Textbook.qppm.json`):
7,397.56 days, ×40.40 the program row and ×11.10 GE2021's PPM row. -/
theorem qppm_bound : qppmBound = 639149412380453000 ∧
    qppmBound / (86400 * 10 ^ 9) = 639149412380453 / 86400000000 ∧
    qppmBound / progBound = 639149412380453 / 15822177361920 ∧
    qppmBound / GE.qppmBound = 639149412380453 / 57601240479443 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [qppmBound, progBound, GE.qppmBound]

/-- The written QEC bound, exactly (ns): the longest path of the complete stage, checked by the
checker of record (`Audit/Textbook/Resource/Reports/HierarchicalRuntime/Textbook.qec.json`) with
`walk shared-calls`: 3,138.66 days, ×0.4243 the PPM row and ×2,879 GE2021's QEC row; the System
deadline is ×1.243 the QEC row. -/
theorem qec_bound : qecBound = 271180352386650000 ∧
    qecBound / (86400 * 10 ^ 9) = 1807869015911 / 576000000 ∧
    qecBound / qppmBound = 271180352386650 / 639149412380453 ∧
    qecBound / GE.qecBound = 135590176193325 / 47089494736 ∧
    systemNs / qecBound = 112342714017113437 / 90393450795550000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [qecBound, qppmBound, GE.qecBound, systemNs]

/-- The System deadline in days: 3,900.79. -/
theorem system_days : systemNs / (86400 * 10 ^ 9) = 112342714017113437 / 28800000000000 := by
  norm_num [systemNs]

/-- Against GE2021, row by row, exactly: the program row ×882.1 and the System deadline ×275.3;
and the System deadline ×21.30 the program row (GE2021: ×68.26). -/
theorem against_ge2021 :
    progBound / GE.progBound = 31644354723840 / 35872445951 ∧
      systemNs / GE.systemNs = 337028142051340311 / 1224263449561664 ∧
      systemNs / progBound = 112342714017113437 / 5274059120640000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, GE.progBound, systemNs, GE.systemNs]

end FormalRV.Audit.Textbook.HierarchicalRuntime
