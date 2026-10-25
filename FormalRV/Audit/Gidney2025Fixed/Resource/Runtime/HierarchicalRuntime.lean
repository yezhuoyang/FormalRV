import FormalRV.Resource.Runtime.WrittenSpec
import FormalRV.Audit.Gidney2025.Resource.Runtime.HierarchicalRuntime

/-!
# Gidney2025Fixed: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/Gidney2025Fixed.<stage>.services`: a tick and the duration
of every primitive of the layer) and written bound (`Gidney2025Fixed.<stage>.runtime`) are read as Lean
terms. The services are Gidney2025's at `d = 27` (the factory contracts unchanged); the QEC
stage's are Gidney2025's own file, which prices rounds, not distances
(`Gidney2025.HierarchicalRuntime.qec_assumptions`). The bound's
meaning is `FormalRV.Resource.Runtime.longestPath`: the longest path of the stage's dependency graph
at the point (Ekerå–Håstad `s = 1`, 50,064 primes), every primitive priced by the services, is at
most the bound. Whether the complete stage satisfies it is checked by the checker of record on a
certificate of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025Fixed.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.prog.services"
runtime_bound progBound from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.prog.runtime"
runtime_services qppmServices from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.qppm.runtime"
runtime_bound qecBound from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.qec.runtime"

/-- Full program: 1-µs ticks; a Toffoli takes one `d = 27`-µs lattice-surgery period; every other
operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 1000 ∧ progServices.services.map Service.ticks = [0, 27] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program: a joint measurement `d = 27` µs, a single measurement 1 µs, the reaction 10 µs,
a CCZ-type or `|T>` state 150 µs, `|Y+>` 0, a rotation's T step 38 µs. No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 1000 ∧
      qppmServices.services.map Service.ticks = [0, 27, 1, 10, 150, 150, 0, 38] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- The written bounds, exactly (ns): the longest paths of the complete stages at the point,
checked by the checker of record (`Resource/Reports/HierarchicalRuntime/Gidney2025Fixed.<stage>.json`). -/
theorem bounds :
    progBound = 60519016971000 ∧ qppmBound = 639156551882000 ∧ qecBound = 701164313189000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The System row: the listing's written program deadline, validated by the VM in strict mode
(`Resource/Reports/HierarchicalRuntime/Gidney2025Fixed.system.json`). -/
def systemNs : ℚ := 2763825129468018

/-- The full program's longest path: 16.811 h; the PPM program's: 177.54 h; the QEC program's:
194.77 h; the System row: 31.99 d. -/
theorem hours : progBound / (3600 * 10 ^ 9) = 6724335219 / 400000000 ∧
    qppmBound / (3600 * 10 ^ 9) = 319578275941 / 1800000000 ∧
    qecBound / (3600 * 10 ^ 9) = 701164313189 / 3600000000 ∧
    systemNs / (86400 * 10 ^ 9) = 153545840526001 / 4800000000000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, systemNs]

/-- The table's gaps, each the ratio to the preceding row, exactly. -/
theorem gaps :
    qppmBound / progBound = 639156551882 / 60519016971 ∧
      qecBound / qppmBound = 701164313189 / 639156551882 ∧
      systemNs / qecBound = 1381912564734009 / 350582156594500 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, systemNs]

#verify_clean prog_assumptions
#verify_clean qppm_assumptions
#verify_clean bounds
#verify_clean hours
#verify_clean gaps

end FormalRV.Audit.Gidney2025Fixed.HierarchicalRuntime
