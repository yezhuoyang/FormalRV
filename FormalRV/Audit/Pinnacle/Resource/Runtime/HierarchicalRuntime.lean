import FormalRV.Resource.Runtime.WrittenSpec

/-!
# Pinnacle: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/Pinnacle.<stage>.services`: a tick and the duration of
every primitive of the layer, nothing else) and written bound (`Pinnacle.<stage>.runtime`) are read
as Lean terms. The bound's meaning is `FormalRV.Resource.Runtime.longestPath`: the longest path of
the stage's dependency graph at the assumed point, every primitive priced by the services, is at
most the bound. Whether the complete stage satisfies it is checked by the checker of record on a
certificate of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel. This module pins the assumptions and the
exact arithmetic of the rows that are established.

The PPM, QEC and System rows are established. The PPM and QEC bounds were computed again on
4 December 2026 with the planner fixed on 17 November 2026 (a cut of a stage into units could drop a
dependency) and the wide-parity planning of 4 December (`README.md`). The program bound was checked
before the planner fix and is not established; for it the theorems below pin the written file and
its arithmetic only. The PPM and QEC
stages are walked with `walk marks`, `walk wide-parities` and `walk free-table-indices` (their
`.runtime`), which only add dependencies or leave a count unchanged. The System row is the listing's written program deadline,
validated by the VM in strict mode.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Pinnacle.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices from "FormalRV/Audit/Pinnacle/Resource/Runtime/Pinnacle.prog.services"
runtime_bound progBound from "FormalRV/Audit/Pinnacle/Resource/Runtime/Pinnacle.prog.runtime"
runtime_services qppmServices from "FormalRV/Audit/Pinnacle/Resource/Runtime/Pinnacle.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/Pinnacle/Resource/Runtime/Pinnacle.qppm.runtime"
runtime_services qecServices from "FormalRV/Audit/Pinnacle/Resource/Runtime/Pinnacle.qec.services"
runtime_bound qecBound from "FormalRV/Audit/Pinnacle/Resource/Runtime/Pinnacle.qec.runtime"

/-- Full QParam program: 18/49-us ticks; a Jones Toffoli takes 4/(1 - 0.02) + 1 logical cycles of
18 us (four T injections at the magic engine's reject rate and one measurement); every other
operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 18000 / 49 ∧ progServices.services.map Service.ticks = [0, 249] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program: a joint or single measurement and a rotation's T step take one 18-us logical
cycle, a reaction 10 us, a CCZ or T preparation 18/0.98 us, a Y preparation zero. No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 2000 / 49 ∧
      qppmServices.services.map Service.ticks = [0, 441, 441, 245, 450, 450, 0, 441] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program: a syndrome or readout round 1 us, a decode 10 us, a T state 18 us after its
production starts. No limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 1000 ∧ qecServices.services.map Service.ticks = [0, 1, 1, 10, 18] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bounds, exactly (ns): the full program's longest path at the assumed point, the
ceiling of 1,189,510,062,156,000/7 ns, checked before the planner fix of 17 November 2026 and not
established since; the PPM program's and the QEC program's, checked after it by the checker of
record (`Resource/Reports/HierarchicalRuntime/Pinnacle.<stage>.json`);
1,866,410,344 Toffolis covered, four T states each at the PPM and QEC layers. -/
theorem bounds :
    progBound = 169930008879429 ∧ qppmBound = 2431697345630000 ∧ qecBound = 2530939017844000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The System row: the listing's written program deadline on the machine of the seven-audit standard
(`Resource/Inputs/Standard/Pinnacle.machine`), validated by the VM in strict mode
(`Resource/Reports/HierarchicalRuntime/Pinnacle.system.json`), about 3.69 years. -/
def systemNs : ℚ := 116377453281404243

/-- The paper's runtime per shot, its formula at our assumed point (the paper prints none there):
t = 18 us × (2/(3·0.98) + 1/3) × 10,670,673,360 logical cycles (`Pinnacle.success`). -/
def paperNs : ℚ := 9539581983840000 / 49

/-- The table's gaps, each the ratio to the preceding row, exactly: the program row against the
paper's formula (47.20 h against 54.08 h; the program row is not established), the PPM row against
the program row (675.47 h, ×14.31), the QEC row against the PPM row (703.04 h, ×1.041), the System
row against the QEC row (3.69 years, ×45.98). -/
theorem gaps :
    progBound / paperNs = 2775523478364007 / 3179860661280000 ∧
      qppmBound / progBound = 2431697345630000 / 169930008879429 ∧
      qecBound / qppmBound = 1265469508922 / 1215848672815 ∧
      systemNs / qecBound = 116377453281404243 / 2530939017844000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, paperNs, systemNs]

end FormalRV.Audit.Pinnacle.HierarchicalRuntime
