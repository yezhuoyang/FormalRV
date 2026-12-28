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

The first rows are those of the repetition-cat chip at distance 15, on the four stages at the
audit root: `AliceBob.prog`, `AliceBob.qppm`, `AliceBob.qec` and the listing `AliceBob.sysprog`.
The rows of the LDPC-cat chip (`ldpc*`) are those of `AliceBobLdpc.prog`, `AliceBobLdpc.qppm`,
`AliceBobLdpc.qec` and the listing of `Resource/Inputs/Standard_ldpc_cat`.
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
    progBound = 18753241878000 ∧ qppmBound = 98920823407000 ∧ qecBound = 50216930236000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The paper's estimate per shot: 24,926,790,112 error-correction cycles of 1 us on the
repetition-cat chip at `d = 15` (Eq. `eq:Tshot`, Table `tab:rep_cat_recap`: `2.493·10¹⁰` cycles,
6.92 hours; `PaperModel.rep_cycles_per_shot`). -/
def paperNs : ℚ := 24926790112000

/-- The System row: the listing's written program deadline, validated by the VM in strict mode
on the machine of the seven-audit standard (`Resource/Inputs/Standard/`,
`Resource/Reports/HierarchicalRuntime/AliceBob.system.json`). -/
def systemNs : ℚ := 2025009740062490

/-- The rows in days: the program's longest path 0.2171 d, the PPM program's 1.1449 d, the QEC
program's 0.5812 d. -/
theorem days : progBound / (86400 * 10 ^ 9) = 347282257 / 1600000000 ∧
    qppmBound / (86400 * 10 ^ 9) = 98920823407 / 86400000000 ∧
    qecBound / (86400 * 10 ^ 9) = 12554232559 / 21600000000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound]

/-- The table's gaps, each the ratio to the preceding row, exactly. -/
theorem gaps :
    progBound / paperNs = 1339517277 / 1780485008 ∧
      qppmBound / progBound = 14131546201 / 2679034554 ∧
      qecBound / qppmBound = 50216930236 / 98920823407 ∧
      systemNs / qecBound = 202500974006249 / 5021693023600 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [progBound, qppmBound, qecBound, paperNs, systemNs]

/-! ## The LDPC-cat chip -/

runtime_services ldpcProgServices
  from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBobLdpc.prog.services"
runtime_bound ldpcProgBound
  from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBobLdpc.prog.runtime"
runtime_services ldpcQppmServices
  from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBobLdpc.qppm.services"
runtime_bound ldpcQppmBound
  from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBobLdpc.qppm.runtime"
runtime_services ldpcQecServices
  from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBobLdpc.qec.services"
runtime_bound ldpcQecBound from "FormalRV/Audit/AliceBob/Resource/Runtime/AliceBobLdpc.qec.runtime"

/-- Full QParam program on the LDPC-cat chip: the services of the repetition-cat chip's row, the
cadence being 21 cycles on both chips. -/
theorem ldpc_prog_assumptions :
    ldpcProgServices.tickNs = 1000 ∧ ldpcProgServices.services.map Service.ticks = [0, 42, 21] ∧
      ldpcProgServices.services.all (·.cap = none) ∧ ldpcProgServices.factory = none :=
  ⟨by norm_num [ldpcProgServices], rfl, rfl, rfl⟩

/-- PPM program on the LDPC-cat chip: joint measurement 16 us (one surgery involving the block,
`d_LDPC = 16` cycles), single measurement 1 us, reaction 10 us, CCZ-type and T preparations 21 us,
Y preparation 7 us, a rotation's T step 27 us. No limits. -/
theorem ldpc_qppm_assumptions :
    ldpcQppmServices.tickNs = 1000 ∧
      ldpcQppmServices.services.map Service.ticks = [0, 16, 1, 10, 21, 21, 7, 27] ∧
      ldpcQppmServices.services.all (·.cap = none) ∧ ldpcQppmServices.factory = none :=
  ⟨by norm_num [ldpcQppmServices], rfl, rfl, rfl⟩

/-- QEC program on the LDPC-cat chip: a syndrome or readout round 1 us, a decode 10 us, a magic
state 21 us. No limits. -/
theorem ldpc_qec_assumptions :
    ldpcQecServices.tickNs = 1000 ∧ ldpcQecServices.services.map Service.ticks = [0, 1, 1, 10, 21] ∧
      ldpcQecServices.services.all (·.cap = none) ∧ ldpcQecServices.factory = none :=
  ⟨by norm_num [ldpcQecServices], rfl, rfl, rfl⟩

/-- The written bounds of the LDPC-cat chip's stages, exactly (ns): the longest paths the checker
of record computed at the paper's point
(`Resource/Reports/HierarchicalRuntime/AliceBobLdpc.<stage>.json`). The program's is the
repetition-cat chip's: the two stages hold one program and the services are the same. In the QEC
stage the block `[[5045, 1434, 16]]` is one wire. -/
theorem ldpc_bounds :
    ldpcProgBound = 18753241878000 ∧ ldpcQppmBound = 103478972103000 ∧
      ldpcQecBound = 113394521225000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [ldpcProgBound, ldpcQppmBound, ldpcQecBound]

/-- The paper's estimate per shot on the LDPC-cat chip: 28,227,082,456 error-correction cycles of
1 us (Eq. `eq:Tshot-ldpc`: `2.82·10¹⁰` cycles, 7.84 hours; `PaperModel.ldpc_cycles_per_shot`). -/
def ldpcPaperNs : ℚ := 28227082456000

/-- The System row of the LDPC-cat chip: the listing's written program deadline, validated by the
VM in strict mode on the machine of the seven-audit standard for that chip
(`Resource/Inputs/Standard_ldpc_cat/`,
`Resource/Reports/HierarchicalRuntime/AliceBobLdpc.system.json`). -/
def ldpcSystemNs : ℚ := 999704798731295

/-- The LDPC-cat chip's rows in days: the program's longest path 0.2171 d, the PPM program's
1.1977 d, the QEC program's 1.3124 d. -/
theorem ldpc_days : ldpcProgBound / (86400 * 10 ^ 9) = 347282257 / 1600000000 ∧
    ldpcQppmBound / (86400 * 10 ^ 9) = 11497663567 / 9600000000 ∧
    ldpcQecBound / (86400 * 10 ^ 9) = 4535780849 / 3456000000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [ldpcProgBound, ldpcQppmBound, ldpcQecBound]

/-- The gaps of the LDPC-cat chip's table, each the ratio to the preceding row, exactly. -/
theorem ldpc_gaps :
    ldpcProgBound / ldpcPaperNs = 9376620939 / 14113541228 ∧
      ldpcQppmBound / ldpcProgBound = 11497663567 / 2083693542 ∧
      ldpcQecBound / ldpcQppmBound = 113394521225 / 103478972103 ∧
      ldpcSystemNs / ldpcQecBound = 199940959746259 / 22678904245000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [ldpcProgBound, ldpcQppmBound, ldpcQecBound, ldpcPaperNs, ldpcSystemNs]

end FormalRV.Audit.AliceBob.HierarchicalRuntime
