import FormalRV.Resource.Runtime.WrittenSpec

/-!
# GidneyEkera2021Fixed: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/GE2021Fixed.<stage>.services`: a tick and the duration of
every primitive of the layer) and written bound (`GidneyEkera2021Fixed.<stage>.runtime`) are read as Lean terms.
The services are GE2021's at `d = 31`. The bound's meaning is
`FormalRV.Resource.Runtime.longestPath`: the longest path of the stage's dependency graph at the
input, every primitive priced by the services, is at most the bound. Whether the complete stage
satisfies it is checked by the checker of record on a certificate of the exact stage
(`export_hierarchy --hrs check`, report in `Resource/Reports/HierarchicalRuntime/`), not by the
kernel.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021Fixed.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/GE2021Fixed.prog.services"
runtime_bound progBound from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/GE2021Fixed.prog.runtime"
runtime_services qppmServices from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/GE2021Fixed.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/GE2021Fixed.qppm.runtime"
runtime_services qecServices from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/GE2021Fixed.qec.services"
runtime_bound qecBound from "FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/GE2021Fixed.qec.runtime"

/-- Full program: 500-ns ticks; a carry Toffoli 10 µs (the reaction), a lookup Toffoli
`d/2 = 15.5 µs` at `d = 31`; every other operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 500 ∧ progServices.services.map Service.ticks = [0, 20, 31] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program: a joint measurement `d = 31` µs, a single measurement 1 µs, the reaction 10 µs,
a CCZ-type or `|T>` state `5d = 155` µs, `|Y+>` 0, a rotation's T step 42 µs. No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 500 ∧
      qppmServices.services.map Service.ticks = [0, 62, 2, 20, 310, 310, 0, 84] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program: a syndrome round 1 µs, a readout round 1 µs, a decode 10 µs, a magic state 155 µs.
No limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 500 ∧ qecServices.services.map Service.ticks = [0, 2, 2, 20, 310] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bounds, exactly (ns): the longest paths of the complete stages at the point,
checked by the checker of record (`Resource/Reports/HierarchicalRuntime/GE2021Fixed.<stage>.json`). -/
theorem bounds :
    progBound = 10069152040000 ∧ qppmBound = 11504525379025000 ∧ qecBound = 21174758303000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The System row: the listing's written program deadline, validated by the VM in strict mode
(`Resource/Reports/HierarchicalRuntime/GE2021Fixed.system.json`). -/
def systemNs : ℚ := 411062122561245

/-- The full program's longest path: 2.797 h; the PPM program's: 3,195.70 h; the QEC program's:
5.882 h; the System row: 4.758 d. -/
theorem hours : progBound / (3600 * 10 ^ 9) = 251728801 / 90000000 ∧
    qppmBound / (3600 * 10 ^ 9) = 460181015161 / 144000000 ∧
    qecBound / (3600 * 10 ^ 9) = 21174758303 / 3600000000 ∧
    systemNs / (86400 * 10 ^ 9) = 411062122561245 / 86400000000000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, systemNs]

/-- The table's gaps, each the ratio to the preceding row, exactly. -/
theorem gaps :
    qppmBound / progBound = 2300905075805 / 2013830408 ∧
      qecBound / qppmBound = 21174758303 / 11504525379025 ∧
      systemNs / qecBound = 411062122561245 / 21174758303000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, systemNs]

#verify_clean prog_assumptions
#verify_clean qppm_assumptions
#verify_clean qec_assumptions
#verify_clean bounds
#verify_clean hours
#verify_clean gaps

end FormalRV.Audit.GidneyEkera2021Fixed.HierarchicalRuntime
