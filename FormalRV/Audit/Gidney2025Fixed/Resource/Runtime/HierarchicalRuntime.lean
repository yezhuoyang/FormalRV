import FormalRV.Resource.Runtime.WrittenSpec
import FormalRV.Verifier.ProofGate

/-!
# Gidney2025Fixed: the written runtime specifications of the hierarchy

Each stage's assumptions (`Resource/Runtime/Gidney2025Fixed.<stage>.services`: a tick and the
duration of every primitive of the layer) and written bound (`Gidney2025Fixed.<stage>.runtime`) are
read as Lean terms. The services are Gidney2025's at `d = 27`: a lattice-surgery period of `d` µs,
the CCZ factory's six periods `6d = 162` µs, and the reaction scaled with the syndrome volume of a
window, `10 µs·(27/25)³ = 12.598` µs. The bound's meaning is
`FormalRV.Resource.Runtime.longestPath`: the longest path of the stage's dependency graph at the
point (Ekerå–Håstad `s = 1`, 50,064 primes), every primitive priced by the services, is at most the
bound. Whether the complete stage satisfies it is checked by the checker of record on a certificate
of the exact stage (`export_hierarchy --hrs check`, report in
`Resource/Reports/HierarchicalRuntime/`), not by the kernel.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025Fixed.HierarchicalRuntime

open FormalRV.Resource.Runtime

runtime_services progServices
  from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.prog.services"
runtime_bound progBound from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.prog.runtime"
runtime_services qppmServices
  from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.qppm.services"
runtime_bound qppmBound from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.qppm.runtime"
runtime_services qecServices
  from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.qec.services"
runtime_bound qecBound from "FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed.qec.runtime"

/-- Full program: 1-µs ticks; a Toffoli takes one `d = 27`-µs lattice-surgery period; every other
operation takes zero time. No limits. -/
theorem prog_assumptions :
    progServices.tickNs = 1000 ∧ progServices.services.map Service.ticks = [0, 27] ∧
      progServices.services.all (·.cap = none) ∧ progServices.factory = none :=
  ⟨by norm_num [progServices], rfl, rfl, rfl⟩

/-- PPM program (1-ns ticks): a joint measurement `d = 27` µs, a single measurement 1 µs, the
reaction 12.598 µs, a CCZ-type or `|T>` state `6d = 162` µs, `|Y+>` 0, a rotation's T step
40.598 µs. No limits. -/
theorem qppm_assumptions :
    qppmServices.tickNs = 1 ∧
      qppmServices.services.map Service.ticks =
        [0, 27000, 1000, 12598, 162000, 162000, 0, 40598] ∧
      qppmServices.services.all (·.cap = none) ∧ qppmServices.factory = none :=
  ⟨by norm_num [qppmServices], rfl, rfl, rfl⟩

/-- QEC program (1-ns ticks): a syndrome round 1 µs, a readout round 1 µs, a decode 12.598 µs, a
magic state `6d = 162` µs. No limits. -/
theorem qec_assumptions :
    qecServices.tickNs = 1 ∧
      qecServices.services.map Service.ticks = [0, 1000, 1000, 12598, 162000] ∧
      qecServices.services.all (·.cap = none) ∧ qecServices.factory = none :=
  ⟨by norm_num [qecServices], rfl, rfl, rfl⟩

/-- The written bounds, exactly (ns): the longest paths of the complete stages at the point,
checked by the checker of record
(`Resource/Reports/HierarchicalRuntime/Gidney2025Fixed.<stage>.json`). -/
theorem bounds :
    progBound = 63952387947000 ∧ qppmBound = 656370563526246 ∧ qecBound = 761003615162258 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The System row: the listing's written program deadline, validated by the VM in strict mode
(`Resource/Reports/HierarchicalRuntime/Gidney2025Fixed.system.json`). -/
def systemNs : ℚ := 2826285906761919

/-- The full program's longest path: 17.765 h; the PPM program's: 182.33 h; the QEC program's:
211.39 h (the planner of 17 November 2026); the System row: 32.71 d. -/
theorem hours : progBound / (3600 * 10 ^ 9) = 7105820883 / 400000000 ∧
    qppmBound / (3600 * 10 ^ 9) = 109395093921041 / 600000000000 ∧
    qecBound / (3600 * 10 ^ 9) = 380501807581129 / 1800000000000 ∧
    systemNs / (86400 * 10 ^ 9) = 104677255805997 / 3200000000000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, systemNs]

/-- The table's gaps, each the ratio to the preceding row, exactly. -/
theorem gaps :
    qppmBound / progBound = 109395093921041 / 10658731324500 ∧
      qecBound / qppmBound = 380501807581129 / 328185281763123 ∧
      systemNs / qecBound = 2826285906761919 / 761003615162258 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, systemNs]

#verify_clean prog_assumptions
#verify_clean qppm_assumptions
#verify_clean qec_assumptions
#verify_clean bounds
#verify_clean hours
#verify_clean gaps

end FormalRV.Audit.Gidney2025Fixed.HierarchicalRuntime
