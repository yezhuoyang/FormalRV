import FormalRV.Resource.Runtime.WrittenSpec

/-!
# Beverland2022: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/Beverland2022.<stage>.services`: a tick and the duration
of every primitive of the layer, nothing else) and written bound (`Beverland2022.<stage>.runtime`)
are read as Lean terms. The bound's meaning is `FormalRV.Resource.Runtime.longestPath`: the longest
path of the stage's dependency graph at the assumed point, every primitive priced by the services,
is at most the bound. Whether the complete stage satisfies it is checked by the checker of record on
a certificate of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel. This module pins the assumptions and the
exact arithmetic of the rows that are established.

Only the program row is established. The PPM stage (`Beverland2022.qppm`, PSSPC with four-T
Toffolis) plans to 3.17·10⁹ unit applications, none of which recurs, so its walk does not finish
in memory; the QEC stage has no report yet; there is no System report (README).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices from "FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022.prog.services"
runtime_bound progBound from "FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022.prog.runtime"
runtime_services qppmServices from "FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022.qppm.services"
runtime_services qecServices from "FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022.qec.services"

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
    qppmServices.tickNs = 5200 ∧ qppmServices.services.map Service.ticks = [0, 1, 1, 0, 0, 0, 0, 1] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program: a syndrome or readout round 400 ns (4 t_gate + 2 t_meas), a decode at once, a T
state 72.8 us after its production starts. No limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 400 ∧ qecServices.services.map Service.ticks = [0, 1, 1, 0, 182] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bound of the established row, exactly (ns): the full program's longest path at
the assumed point, checked by the checker of record
(`Resource/Reports/HierarchicalRuntime/Beverland2022.prog.json`), 2,728,213,246 Toffolis covered. -/
theorem bounds : progBound = 42142042534800 := by
  norm_num [progBound]

/-- The paper's runtime: t = tau(d) C = 17 hours 43 mins at d = 13 (html:2334). -/
def paperNs : ℚ := 63780000000000

/-- The program row against the paper, exactly: 11.706 h against 17.717 h. -/
theorem gaps : progBound / paperNs = 35118368779 / 53150000000 := by
  norm_num [progBound, paperNs]

end FormalRV.Audit.Beverland2022.HierarchicalRuntime
