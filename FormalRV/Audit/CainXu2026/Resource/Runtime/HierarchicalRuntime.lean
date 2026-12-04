import FormalRV.Resource.Runtime.WrittenSpec

/-!
# CainXu2026: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/CainXu2026.<stage>.services`: a tick and the duration of
every primitive of the layer, nothing else) and written bound (`CainXu2026.<stage>.runtime`) are read
as Lean terms. The bound's meaning is `FormalRV.Resource.Runtime.longestPath`: the longest path
of the stage's dependency graph at the input, every primitive priced by the services, is at
most the bound. Whether the complete stage satisfies it is checked by the checker of record on
a certificate of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel. This module pins the assumptions
and the exact arithmetic of the table.

The program and PPM rows are established. The QEC bound was checked by the planner before its fix
of 17 November 2026 (a cut of a stage into units could drop a dependency) and is not established:
the corrected planner exceeds the 24 GB machine on this stage (owner, 2026-12-04; `README.md`), so
the theorems below pin its written file and arithmetic only.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices from "FormalRV/Audit/CainXu2026/Resource/Runtime/CainXu2026.prog.services"
runtime_bound progBound from "FormalRV/Audit/CainXu2026/Resource/Runtime/CainXu2026.prog.runtime"
runtime_services qppmServices from "FormalRV/Audit/CainXu2026/Resource/Runtime/CainXu2026.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/CainXu2026/Resource/Runtime/CainXu2026.qppm.runtime"
runtime_services qecServices from "FormalRV/Audit/CainXu2026/Resource/Runtime/CainXu2026.qec.services"
runtime_bound qecBound from "FormalRV/Audit/CainXu2026/Resource/Runtime/CainXu2026.qec.runtime"

/-- Full QParam program: 40-ms ticks; a Toffoli (CCZ teleportation with its fix-ups) takes 40 ms; every other operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 40000000 ∧ progServices.services.map Service.ticks = [0, 1] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program: 1/3-ms ticks; a layer of joint measurements 40/3 ms, single measurement 1 ms, reaction 1 ms, CCZ and T preparations 240 ms, Y preparation 0, a rotation's T step 46/3 ms. No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 1000000 / 3 ∧ qppmServices.services.map Service.ticks = [0, 40, 3, 3, 720, 720, 0, 46] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program: a syndrome or readout round 1 ms, a decode 1 ms, a magic state 240 ms. No limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 1000000 ∧ qecServices.services.map Service.ticks = [0, 1, 1, 1, 240] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bounds, exactly (ns): the longest paths of the complete stages at the paper
point, checked by the checker of record (`Resource/Reports/HierarchicalRuntime/CainXu2026.<stage>.json`),
the QEC bound before the planner fix of 17 November 2026 and not established since.
The PPM and QEC stages are planned one table-write row and one lookup call at a time, and composed
by per-record marks (`depsOK_append_frontier`): a unit waits only for the earlier accesses of the
records it touches. -/
theorem bounds :
    progBound = 1884588680000000 ∧ qppmBound = 48217729910000000 ∧
      qecBound = 3795181144287000000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The full program's longest path in days: 1,884,588,680,000,000 ns = 21.81 d. Cain et al.'s
97-day estimate includes repetitions, so no gap to it is formed. -/
theorem prog_days : progBound / (86400 * 10 ^ 9) = 47114717 / 2160000 := by
  norm_num [progBound]

/-- The table's gaps, each the ratio to the preceding row, exactly; the second is to the QEC bound
checked before the planner fix, which is not established. -/
theorem gaps :
    qppmBound / progBound = 4821772991 / 188458868 ∧
      qecBound / qppmBound = 3795181144287 / 48217729910 := by
  refine ⟨?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

end FormalRV.Audit.CainXu2026.HierarchicalRuntime
