import FormalRV.Resource.Runtime.WrittenSpec

/-!
# Gidney2025: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/Gidney2025.<stage>.services`: a tick and the duration of
every primitive of the layer, nothing else) and written bound (`Gidney2025.<stage>.runtime`) are read
as Lean terms. The bound's meaning is `FormalRV.Resource.Runtime.longestPath`: the longest path
of the stage's dependency graph at the input, every primitive priced by the services, is at
most the bound. Whether the complete stage satisfies it is checked by the checker of record on
a certificate of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel. This module pins the assumptions
and the exact arithmetic of the table.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices from "FormalRV/Audit/Gidney2025/Resource/Runtime/Gidney2025.prog.services"
runtime_bound progBound from "FormalRV/Audit/Gidney2025/Resource/Runtime/Gidney2025.prog.runtime"
runtime_services qppmServices from "FormalRV/Audit/Gidney2025/Resource/Runtime/Gidney2025.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/Gidney2025/Resource/Runtime/Gidney2025.qppm.runtime"
runtime_services qecServices from "FormalRV/Audit/Gidney2025/Resource/Runtime/Gidney2025.qec.services"
runtime_bound qecBound from "FormalRV/Audit/Gidney2025/Resource/Runtime/Gidney2025.qec.runtime"

/-- Full QParam program: 1-us ticks; a Toffoli takes one 25-us lattice-surgery period; every other operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 1000 ∧ progServices.services.map Service.ticks = [0, 25] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program: joint measurement 25 us, single measurement 1 us, reaction 10 us, CCZ and T preparations 150 us, Y preparation 0, a rotation's T step 36 us. No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 1000 ∧ qppmServices.services.map Service.ticks = [0, 25, 1, 10, 150, 150, 0, 36] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program: a syndrome or readout round 1 us, a decode 10 us, a magic state 150 us. No limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 1000 ∧ qecServices.services.map Service.ticks = [0, 1, 1, 10, 150] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bounds, exactly (ns): the longest paths of the complete stages at the input,
checked by the checker of record (`Resource/Reports/HierarchicalRuntime/Gidney2025.<stage>.json`). -/
theorem bounds :
    progBound = 13471868200000 ∧ qppmBound = 152019319386000 ∧ qecBound = 111177031349000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The reproduced paper calculation: the authors' `main4_print_cost_breakdown_table.py`,
44,017,744 ms per shot (12.227 h). -/
def paperNs : ℚ := 44017744000000

/-- The System row: the listing's written program deadline, derived by the compiler for the
cold-storage QEC program and validated by the VM in strict mode
(`Resource/Inputs/Strict_q1054k_shares/`, `Resource/Reports/HierarchicalRuntime/Gidney2025.system.json`). -/
def systemNs : ℚ := 609553334398122

/-- The table's gaps, each the ratio to the preceding row, exactly. -/
theorem gaps :
    progBound / paperNs = 67359341 / 220088720 ∧
      qppmBound / progBound = 76009659693 / 6735934100 ∧
      qecBound / qppmBound = 111177031349 / 152019319386 ∧
      systemNs / qecBound = 304776667199061 / 55588515674500 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, paperNs, systemNs]

end FormalRV.Audit.Gidney2025.HierarchicalRuntime
