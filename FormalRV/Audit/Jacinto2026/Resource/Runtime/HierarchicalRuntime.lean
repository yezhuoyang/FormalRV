import FormalRV.Resource.Runtime.WrittenSpec

/-!
# Jacinto2026: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/Jacinto2026.<stage>.services`: a tick and the duration
of every primitive of the layer, nothing else) and written bound (`Jacinto2026.<stage>.runtime`)
are read as Lean terms. The bound's meaning is `FormalRV.Resource.Runtime.longestPath`: the
longest path of the stage's dependency graph at the input, every primitive priced by the services,
is at most the bound. Whether the complete stage satisfies it is checked by the checker of record
on a certificate of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel. This module pins the assumptions
and the exact arithmetic of the table.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Jacinto2026.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices from "FormalRV/Audit/Jacinto2026/Resource/Runtime/Jacinto2026.prog.services"
runtime_bound progBound from "FormalRV/Audit/Jacinto2026/Resource/Runtime/Jacinto2026.prog.runtime"
runtime_services qppmServices from "FormalRV/Audit/Jacinto2026/Resource/Runtime/Jacinto2026.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/Jacinto2026/Resource/Runtime/Jacinto2026.qppm.runtime"
runtime_services qecServices from "FormalRV/Audit/Jacinto2026/Resource/Runtime/Jacinto2026.qec.services"
runtime_bound qecBound from "FormalRV/Audit/Jacinto2026/Resource/Runtime/Jacinto2026.qec.runtime"

/-- Full QParam program: 5-ns ticks; the paper's serial cost algebra at `d = 35`, `t_c = 1 µs`,
`t_r = 10 µs` prices one Toffoli of each kind with its CNOTs and fix-ups: an adder bit 1,245 µs,
a lookup node 825 µs, a coset addition bit 1,105 µs, a coset comparison bit 685 µs; every other
operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 5 ∧
      progServices.services.map Service.ticks = [0, 249000, 165000, 221000, 137000] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program: 5-ns ticks; a layer of joint measurements 70 µs (`2d` rounds), single measurement
1 µs, reaction 10 µs, CCZ and T preparations 109.3 µs (factory 4), Y preparation 0, a rotation's
T step 81 µs. No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 5 ∧
      qppmServices.services.map Service.ticks = [0, 14000, 200, 2000, 21860, 21860, 0, 16200] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program: a syndrome or readout round 1 µs, a decode 10 µs, a magic state 109.3 µs.
No limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 5 ∧ qecServices.services.map Service.ticks = [0, 200, 200, 2000, 21860] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bound of the full program, exactly (ns): its longest path at the monolithic point,
checked by the checker of record (`Resource/Reports/HierarchicalRuntime/Jacinto2026.prog.json`). -/
theorem prog_bound : progBound = 1745982675800000 := by
  norm_num [progBound]

/-- The full program's longest path in days: 1,745,982,675,800,000 ns = 20.208 d. -/
theorem prog_days : progBound / (86400 * 10 ^ 9) = 8729913379 / 432000000 := by
  norm_num [progBound]

/-- The author model's attempt: the authors' cost algebra at `c_pad = 28` (`jacinto_model.ml`),
1,759,680,597,366,400 ns = 20.367 d; tab:resource prints 20 d 9 h. -/
def paperNs : ℚ := 1759680597366400

/-- The System row: the listing's written program deadline, validated by the VM in strict
mode (`Resource/Reports/HierarchicalRuntime/Jacinto2026.system.json`). -/
def systemNs : ℚ := 3214528353010346

/-- The table's gaps between established rows, exactly: the program row 0.8% below the author
model; the System deadline against the program row (the PPM and QEC rows are not established). -/
theorem gaps :
    progBound / paperNs = 1091239172375 / 1099800373354 ∧
      systemNs / progBound = 1607264176505173 / 872991337900000 := by
  refine ⟨?_, ?_⟩ <;> norm_num [progBound, paperNs, systemNs]

end FormalRV.Audit.Jacinto2026.HierarchicalRuntime
