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

The program row was computed again after the planner fix of 17 November 2026 (a cut of a stage into
units could drop a dependency) and is unchanged. The PPM bound was checked before that fix and is
not established: the corrected planner exceeds the 24 GB machine on this stage (owner, 2026-12-04;
`README.md`). The QEC bound was checked before that fix and has not yet been computed again. For
these two rows the theorems below pin the written files and their arithmetic only.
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

/-- The written bounds, exactly (ns): the longest paths of the complete stages at the monolithic
point, checked by the checker of record (`Resource/Reports/HierarchicalRuntime/Jacinto2026.<stage>.json`),
the PPM and QEC bounds before the planner fix of 17 November 2026. The PPM stage is walked with `walk marks`: a unit's record marks join its wires as the reference of
the lagging-wire rule; raising a wire only delays, so the bound is still the checked upper bound.
The QEC stage is walked with `walk loop-runs`: a loop whose body makes no call joins its run of
statements as one unit, which changes the units, not the dependencies. -/
theorem bounds : progBound = 1745982675800000 ∧ qppmBound = 149849264450541000 ∧
    qecBound = 590480569252400 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The full program's longest path in days: 20.208 d; the PPM program's: 1,734.37 d; the QEC
program's: 6.834 d. -/
theorem days : progBound / (86400 * 10 ^ 9) = 8729913379 / 432000000 ∧
    qppmBound / (86400 * 10 ^ 9) = 49949754816847 / 28800000000 ∧
    qecBound / (86400 * 10 ^ 9) = 1476201423131 / 216000000000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The author model's attempt: the authors' cost algebra at `c_pad = 28` (`jacinto_model.ml`),
1,759,680,597,366,400 ns = 20.367 d; tab:resource prints 20 d 9 h. -/
def paperNs : ℚ := 1759680597366400

/-- The System row: the listing's written program deadline on the machine of the seven-audit
standard (`Resource/Inputs/Standard/Jacinto2026.machine`), validated by the VM in strict mode
(`Resource/Reports/HierarchicalRuntime/Jacinto2026.system.json`). -/
def systemNs : ℚ := 3895886506273748

/-- The table's gaps, each the ratio to the preceding row, exactly: the program row 0.8% below the
author model, the PPM row ×85.8 the program row, the QEC row ×0.0039 the PPM row, the System
deadline ×6.60 the QEC row; and, as the table also gives them, the QEC row and the System deadline
against the program row (×0.338 and ×2.231). -/
theorem gaps :
    progBound / paperNs = 1091239172375 / 1099800373354 ∧
      qppmBound / progBound = 149849264450541 / 1745982675800 ∧
      qecBound / qppmBound = 2952402846262 / 749246322252705 ∧
      systemNs / qecBound = 973971626568437 / 147620142313100 ∧
      qecBound / progBound = 1476201423131 / 4364956689500 ∧
      systemNs / progBound = 973971626568437 / 436495668950000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, paperNs, systemNs]

end FormalRV.Audit.Jacinto2026.HierarchicalRuntime
