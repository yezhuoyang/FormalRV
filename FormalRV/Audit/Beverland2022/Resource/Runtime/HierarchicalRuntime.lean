import FormalRV.Resource.Runtime.WrittenSpec

/-!
# Beverland2022: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/Beverland2022.<stage>.services`: a tick and the duration
of every primitive of the layer, nothing else) and written bound (`Beverland2022.<stage>.runtime`)
are read as Lean terms. The bound's meaning is `FormalRV.Resource.Runtime.longestPath`: the longest
path of the stage's dependency graph at the assumed point, every primitive priced by the services,
is at most the bound. Whether the complete stage satisfies it is checked by the checker of record on
a certificate of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel. This module pins the assumptions and
the exact arithmetic of the rows that are established.

The program and PPM rows are established. The PPM stage (`Beverland2022.qppm`, PSSPC with four-T
Toffolis) is frame-limited and is walked with `walk marks` (its `.runtime`), which only adds
dependencies. The QEC row of the installed single-tile QEC is not established: its walk did not
finish within the machine's memory (`Beverland2022.qec.json`), and the bound written in
`Beverland2022.qec.runtime` is the earlier two-tile stage's, so it is not read here. The System row
is the listing's written program deadline, validated by the VM in strict mode.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices
  from "FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022.prog.services"
runtime_bound progBound from "FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022.prog.runtime"
runtime_services qppmServices
  from "FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022.qppm.runtime"
runtime_services qecServices
  from "FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022.qec.services"
runtime_bound qecBound from "FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022.qec.runtime"

/-- Full QParam program: 5.2-us ticks (one logical time step at d = 13); a Toffoli takes three
steps, 15.6 us (Eq. 8's 3 M_Tof); every other operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 5200 ∧ progServices.services.map Service.ticks = [0, 3] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program: a joint or single measurement and a rotation's T step take one 5.2-us step;
reactions and state preparations take zero time (Pauli corrections are instantaneous and T states
arrive on command). No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 5200 ∧ qppmServices.services.map Service.ticks =
    [0, 1, 1, 0, 0, 0, 0, 1] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program: a syndrome or readout round 400 ns (4 t_gate + 2 t_meas), a decode at once, a T
state 72.8 us after its production starts. No limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 400 ∧ qecServices.services.map Service.ticks = [0, 1, 1, 0, 182] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bounds of the established rows, exactly (ns): the full program's, the PPM
program's and the single-tile QEC program's longest paths at the assumed point, checked by the
checker of record (`Resource/Reports/HierarchicalRuntime/Beverland2022.<stage>.json`; the QEC
stage walked with `walk marks` and `walk loop-runs`); 2,728,213,246 Toffolis covered, four T
states each at the PPM and QEC layers. -/
theorem bounds : progBound = 42142042534800 ∧ qppmBound = 11423221888624000 ∧
    qecBound = 220026266710400 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The System row: the listing's written program deadline on the machine of the seven-audit
standard (`Resource/Inputs/Standard/Beverland2022.machine`), validated by the VM in strict mode
(`Resource/Reports/HierarchicalRuntime/Beverland2022.system.json`), about 403.5 days. -/
def systemNs : ℚ := 34865563735372224

/-- The paper's runtime: t = tau(d) C = 17 hours 43 mins at d = 13 (html:2334). -/
def paperNs : ℚ := 63780000000000

/-- The table's gaps, exactly: the program row against the paper (11.706 h against 17.717 h), the
PPM row against the program row (×271.065), the QEC row against the PPM row (×0.0193, 61.118 h),
the System row against the QEC row (×158.46). -/
theorem gaps :
    progBound / paperNs = 35118368779 / 53150000000 ∧
      qppmBound / progBound = 2196773440120 / 8104238949 ∧
      qecBound / qppmBound = 68758208347 / 3569756840195 ∧
      systemNs / qecBound = 544774433365191 / 3437910417350 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, paperNs, systemNs]

end FormalRV.Audit.Beverland2022.HierarchicalRuntime
