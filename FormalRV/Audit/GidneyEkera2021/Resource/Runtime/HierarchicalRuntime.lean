import FormalRV.Resource.Runtime.WrittenSpec

/-!
# GE2021: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/GE2021.<stage>.services`: a tick and the duration of
every primitive of the layer, nothing else) and written bound (`GE2021.<stage>.runtime`) are read
as Lean terms. The bound's meaning is `FormalRV.Resource.Runtime.longestPath`: the longest path
of the stage's dependency graph at the input, every primitive priced by the services, is at
most the bound. Whether the complete stage satisfies it is checked by the checker of record on
a certificate of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel. This module pins the assumptions
and the exact arithmetic of the table.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices
  from "FormalRV/Audit/GidneyEkera2021/Resource/Runtime/GE2021.prog.services"
runtime_bound progBound from "FormalRV/Audit/GidneyEkera2021/Resource/Runtime/GE2021.prog.runtime"
runtime_services qppmServices
  from "FormalRV/Audit/GidneyEkera2021/Resource/Runtime/GE2021.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/GidneyEkera2021/Resource/Runtime/GE2021.qppm.runtime"
runtime_services qecServices
  from "FormalRV/Audit/GidneyEkera2021/Resource/Runtime/GE2021.qec.services"
runtime_bound qecBound from "FormalRV/Audit/GidneyEkera2021/Resource/Runtime/GE2021.qec.runtime"

/-- Full QParam program: 500-ns ticks; a carry Toffoli takes 10 us, a lookup Toffoli 13.5 us;
every other operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 500 ∧ progServices.services.map Service.ticks = [0, 20, 27] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program: joint measurement 27 us, single measurement 1 us, reaction 10 us, CCZ and T
preparations 135 us, Y preparation 0, a rotation's T step 38 us. No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 500 ∧
      qppmServices.services.map Service.ticks = [0, 54, 2, 20, 270, 270, 0, 76] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program: a syndrome or readout round 1 us, a decode 10 us, a magic state 135 us.
No limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 500 ∧ qecServices.services.map Service.ticks = [0, 2, 2, 20, 270] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bounds, exactly (ns): the longest paths of the complete stages at the input,
checked by the checker of record (`Resource/Reports/HierarchicalRuntime/GE2021.<stage>.json`). -/
theorem bounds :
    progBound = 17936222975500 ∧ qppmBound = 57601240479443000 ∧ qecBound = 94178989472000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The reproduced paper calculation: `anc/estimate_costs.py` at the title point, 5.0461576 h. -/
def paperNs : ℚ := 18166167360000

/-- The System row: the listing's written program deadline on the machine of the seven-audit
standard (`Resource/Inputs/Standard/GE2021.machine`), validated by the VM in strict mode
(`Resource/Reports/HierarchicalRuntime/GE2021.system.json`). -/
def systemNs : ℚ := 1224263449561664

/-- The table's gaps, each the ratio to the preceding row, exactly. -/
theorem gaps :
    progBound / paperNs = 35872445951 / 36332334720 ∧
      qppmBound / progBound = 115202480958886 / 35872445951 ∧
      qecBound / qppmBound = 94178989472 / 57601240479443 ∧
      systemNs / qecBound = 19129116399401 / 1471546710500 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, paperNs, systemNs]

end FormalRV.Audit.GidneyEkera2021.HierarchicalRuntime
