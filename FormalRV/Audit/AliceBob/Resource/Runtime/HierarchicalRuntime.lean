import FormalRV.Resource.Runtime.WrittenSpec

/-!
# AliceBob: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/AliceBob.<stage>.services`: a tick and the duration of
every primitive of the layer, nothing else) and written bound (`AliceBob.<stage>.runtime`) are read
as Lean terms. The bound's meaning is `FormalRV.Resource.Runtime.longestPath`: the longest path
of the stage's dependency graph at the input, every primitive priced by the services, is at
most the bound. Whether the complete stage satisfies it is checked by the checker of record on
a certificate of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel. This module pins the assumptions
and the exact arithmetic of the table.

The rows are those of the repetition-cat chip at distance 15, on the four stages at the audit
root: `AliceBob.prog`, `AliceBob.qppm`, `AliceBob.qec` and the listing `AliceBob.sysprog`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBob.prog.services"
runtime_bound progBound from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBob.prog.runtime"
runtime_services qppmServices from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBob.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBob.qppm.runtime"
runtime_services qecServices from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBob.qec.services"
runtime_bound qecBound from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBob.qec.runtime"

/-- Full QParam program: 1-us ticks; a Toffoli of an adder or of a comparison takes the two
cadence slots of its bit, 42 us; a Toffoli of a lookup or of a phaseup one cadence slot, 21 us;
every other operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 1000 ∧ progServices.services.map Service.ticks = [0, 42, 21] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program: joint measurement 15 us (one surgery of `d = 15` cycles), single measurement
1 us, reaction 10 us, CCZ-type and T preparations 21 us, Y preparation 7 us, a rotation's T step
26 us. No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 1000 ∧
      qppmServices.services.map Service.ticks = [0, 15, 1, 10, 21, 21, 7, 26] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program: a syndrome or readout round 1 us, a decode 10 us, a magic state 21 us. No
limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 1000 ∧ qecServices.services.map Service.ticks = [0, 1, 1, 10, 21] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bounds, exactly (ns): the longest paths of the complete stages at the paper's
point, checked by the checker of record
(`Resource/Reports/HierarchicalRuntime/AliceBob.<stage>.json`). The QEC stage is walked with
`walk loop-runs`: a loop whose body makes no call joins its run of statements as one unit, so the
row loops that `grid-layers` declares parallel are composed by their dependencies; the bound is
still the checked upper bound. -/
theorem bounds :
    progBound = 17553230730000 ∧ qppmBound = 96736099630000 ∧ qecBound = 49734322623000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The paper's estimate per shot: 24,926,790,112 error-correction cycles of 1 us on the
repetition-cat chip at `d = 15` (Eq. `eq:Tshot`, Table `tab:rep_cat_recap`: `2.493·10¹⁰` cycles,
6.92 hours; `PaperModel.rep_cycles_per_shot`). -/
def paperNs : ℚ := 24926790112000

/-- The System row: the listing's written program deadline, validated by the VM in strict mode
on the machine of the seven-audit standard (`Resource/Inputs/Standard/`,
`Resource/Reports/HierarchicalRuntime/AliceBob.system.json`). -/
def systemNs : ℚ := 2025009740062490

/-- The rows in days: the program's longest path 0.2032 d, the PPM program's 1.1196 d, the QEC
program's 0.5756 d. -/
theorem days : progBound / (86400 * 10 ^ 9) = 195035897 / 960000000 ∧
    qppmBound / (86400 * 10 ^ 9) = 9673609963 / 8640000000 ∧
    qecBound / (86400 * 10 ^ 9) = 1842011949 / 3200000000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The table's gaps, each the ratio to the preceding row, exactly. -/
theorem gaps :
    progBound / paperNs = 1253802195 / 1780485008 ∧
      qppmBound / progBound = 9673609963 / 1755323073 ∧
      qecBound / qppmBound = 49734322623 / 96736099630 ∧
      systemNs / qecBound = 202500974006249 / 4973432262300 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, paperNs, systemNs]

end FormalRV.Audit.AliceBob.HierarchicalRuntime
