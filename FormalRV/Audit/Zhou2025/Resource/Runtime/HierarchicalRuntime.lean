import FormalRV.Resource.Runtime.WrittenSpec

/-!
# Zhou2025: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/Zhou2025.<stage>.services`: a tick and the duration of
every primitive of the layer, nothing else) and written bound (`Zhou2025.<stage>.runtime`) are read
as Lean terms. The bound's meaning is `FormalRV.Resource.Runtime.longestPath`: the longest path
of the stage's dependency graph at the input, every primitive priced by the services, is at
most the bound. Whether the complete stage satisfies it is checked by the checker of record on
a certificate of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel. This module pins the assumptions
and the exact arithmetic of the table.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Zhou2025.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices from "FormalRV/Audit/Zhou2025/Resource/Runtime/Zhou2025.prog.services"
runtime_bound progBound from "FormalRV/Audit/Zhou2025/Resource/Runtime/Zhou2025.prog.runtime"
runtime_services qppmServices from "FormalRV/Audit/Zhou2025/Resource/Runtime/Zhou2025.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/Zhou2025/Resource/Runtime/Zhou2025.qppm.runtime"
runtime_services qecServices from "FormalRV/Audit/Zhou2025/Resource/Runtime/Zhou2025.qec.services"
runtime_bound qecBound from "FormalRV/Audit/Zhou2025/Resource/Runtime/Zhou2025.qec.runtime"

/-- Full QParam program: 0.5-ms ticks; a Toffoli (one auto-corrected CCZ state, its reaction-limited
fix-ups) takes the 1-ms reaction time; every other operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 500 ∧ progServices.services.map Service.ticks = [0, 2000] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program: 500-ns ticks; a layer of joint measurements 1 ms (a transversal gate and one
round), single measurement 0.5 ms, reaction 1 ms, CCZ-type preparation 34 ms, T preparation 7 ms,
Y preparation 0, a rotation's T step 2.5 ms. No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 500 ∧
      qppmServices.services.map Service.ticks = [0, 2000, 1000, 2000, 68000, 14000, 0, 5000] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program: a syndrome round 1 ms, a readout round 0.5 ms, a decode 1 ms, a magic state
34 ms. No limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 500 ∧ qecServices.services.map Service.ticks =
    [0, 2000, 1000, 2000, 68000] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bounds, exactly (ns): the longest paths of the complete stages at the paper
point, checked by the checker of record
(`Resource/Reports/HierarchicalRuntime/Zhou2025.<stage>.json`). The PPM stage is walked with
`walk marks`: a unit's record marks join its wires as the reference of the lagging-wire rule, so its
walk recurs; raising a wire only delays, so the bound is still the checked upper bound. -/
theorem bounds : progBound = 470445788000000 ∧ qppmBound = 580605470433000000 ∧
    qecBound = 35590912855000000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The paper's estimate: 1.07·10⁶ lookup-additions × (0.17 + 0.28) s = 481,500 s
(`main.tex:729-731`). -/
def paperNs : ℚ := 481500000000000

/-- The System row: the listing's written program deadline, validated by the VM in strict
mode (`Resource/Reports/HierarchicalRuntime/Zhou2025.system.json`). -/
def systemNs : ℚ := 779219265470382416

/-- The full program's longest path in days: 5.445 d, 2.3% below the paper's 5.57 d; the PPM
program's: 6,720 d; the QEC program's: 411.9 d. -/
theorem days : progBound / (86400 * 10 ^ 9) = 117611447 / 21600000 ∧
    qppmBound / (86400 * 10 ^ 9) = 64511718937 / 9600000 ∧
    qecBound / (86400 * 10 ^ 9) = 7118182571 / 17280000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The table's gaps, each the ratio to the preceding row, exactly. -/
theorem gaps :
    progBound / paperNs = 117611447 / 120375000 ∧
      qppmBound / progBound = 580605470433 / 470445788 ∧
      qecBound / qppmBound = 35590912855 / 580605470433 ∧
      systemNs / qecBound = 48701204091898901 / 2224432053437500 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, paperNs, systemNs]

end FormalRV.Audit.Zhou2025.HierarchicalRuntime
