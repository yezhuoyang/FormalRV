# Beverland2022: layer runtimes as longest paths, and success row by row

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is planned: its paper, its source program (for the Toffoli census), the timed macros run as one unit (at the prog layer, with the service their Toffolis take). How to set these up: [docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md).

The point is our assumed one ([`../Inputs/Assumed/`](../Inputs/Assumed/)): the paper's (ns, 10⁻⁴) surface-code example at d = 13, with the exponent length `nA + ehL = 3072` that we chose. `HierarchicalRuntime.lean` reads the files and pins the assumptions, the established bounds and their exact gaps. Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/). The paper's success model is [`Beverland2022.success`](Beverland2022.success).

[`RerunOnFailure.lean`](RerunOnFailure.lean): a run is judged by the factor test, which accepts only real factors, and the expected number of runs up to the first accepted one is at most `1/(s·f)` (`expected_runs_of_success`), `f ≥ 0.798` from the paper's own model (`floor_at_paper`). `s` is a hypothesis; that the paper's model describes our compiled run is not proved. `expected_runs_at_assumed`: with the source bound at the assumed point (`≥ 0.9958`, `SourceSuccess.bound_at_assumed`) times that floor, at most `1.259` expected runs against the paper's one; its premises are the facts of the RSA-2048 instance that the source bound needs, independent runs, and the paper's fault model for the compiled run, which needs the fault-tolerant table write (B22 F20).

## Toffolis, as the paper counts them

The paper implements a Toffoli with four T states (Eq. 9, html:2071) in three logical time steps, one Pauli measurement per qubit of its support (html:2045). The stages follow it:

- `.prog`: each Toffoli is priced at three steps of τ(13) = 5.2 µs (`psspc_toffoli`, 15.6 µs).
- `.qppm` (root, the PSSPC stage of `prepare_beverland_psspc --materialize-boundaries --data-axis-synthesis --external-ccz`): every Toffoli calls a four-T Jones helper (`psspcExternalCCZ*`).
- `.qec` (root, `prepare_qec` on that stage with single-tile `Surface [[169,1,13]]` blocks for every wire and `fuse-fanout`; recipe in [`../Inputs/PSSPC/README.md`](../Inputs/PSSPC/README.md)): 0 CCZ-type requests and 10,921,505,308 T states. That is 4 × 2,728,213,246 Toffolis = 10,912,852,984, plus 8,652,324 for the readout's synthesized rotations.

The 2,728,213,246 Toffolis are 0.731 of the paper's M_Tof = 3.73·10⁹ over the same number of lookup-additions. The pinned sample's M_meas = 1,078,154,040 is exactly 2,092 measurements per lookup-addition over 2 × 419 × 615 = 515,370 of them, the count of our 3,072-bit point (the later QDK sample also sets `ne = 3m = 3072` and padding 44). The paper's trace spends about 7,241 CCZ per lookup-addition, ours 5,294 (GE2021's own pricing, 2n + 2^10, is 5,208). The html prints M_Tof = 3.73·10¹⁰ (html:2328). Its own C_min = 1.23·10¹⁰ and M = 1.49·10¹⁰ fit only 3.73·10⁹ (Eq. 8 and 9), so that is the paper's typo.

## The runtime table

| Row | Runtime | Status |
|---|---:|---|
| Paper: t = τ(d) C | 17.717 h | html:2334; C = C_min = M_meas + 3 M_Tof (Eq. 8) |
| `.prog` | 11.706 h (42,142,042,534,800 ns) | established (`Beverland2022.prog.json`, 2,728,213,246 Toffolis covered) |
| `.qppm` | 3,173.1 h (11,423,221,888,624,000 ns) | established with `walk marks` (`Beverland2022.qppm.json`): ×271.1 the program row |
| `.qec` | 61.118 h (220,026,266,710,400 ns) | established with `walk marks` and `walk loop-runs` (`Beverland2022.qec.json`): ×0.0193 the PPM row |
| System `D_sys` | 403.5 days (34,865,563,735,372,224 ns) | VM-validated in strict mode on the machine of the seven-audit standard (`Beverland2022.system.json`): ×158.5 the QEC row |

**The planner of 17 November 2026.** The three layer rows were regenerated on 3 December 2026 with `--hrs both` and `--hrs pin` by `export_hierarchy` (program and PPM rows: built from 66e31ef6f, a clean archive; QEC row: the same archive with `source_events.ml` of 41e82881b, which keeps a unit's cell needs in a hash set, certificates byte-identical) after the planner fix of 17 November 2026 ([docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md), "Known limits": a cut of the stage into units could drop a dependency). The PPM row rose by 0.022% (from 3,172.4 h); the program and QEC rows are unchanged. The System row, a VM verdict, does not use the planner and is unchanged.

### Why each row is what it is

- **Program, ×0.661 of the paper.** Three causes, each measured:
  - The census holds 0.731 of the paper's Toffolis (cost per lookup-addition, above).
  - The paper's C also spends one step on each of its M_meas = 1.08·10⁹ measurements; at this layer a measurement is free (×0.912).
  - The longest path lets independent Toffolis overlap: 11.706 h against 3 × 2,728,213,246 × 5.2 µs = 11.823 h (×0.990).
- **PPM, ×271.1: table writes and frame corrections on shared controls.**
  - The PPM stage prices what the program left free. Every table bit of a lookup is three quarter-rotation measurements on the lookup's control (3.39·10¹² joint measurements, 3.39·10¹² `|Y+>` preparations and 3.40·10¹² single measurements), and every Jones Toffoli corrects its frames after its last measurement.
  - GE2021's PPM row is ×3,211 its program row for the same reason; Beverland's lookups are as many, but its program row is longer.
  - The census agrees with the QEC: 10,912,852,984 T-state preparations (four per Toffoli) and 8,652,324 rotation T steps.
  - **Why the walk needs `walk marks`.** Without it no unit recurs: in each Cuccaro adder, the Pauli-frame records of the 4,185 wires advance 33,492 ticks per adder while the wires advance 23,013, so every one of the 3.17·10⁹ unit applications was a new certificate. With the option, the record marks join the wires as the lagging-wire reference. Raising a wire only delays, so the row is still a checked upper bound. The walk then reuses its units: 149 certificates, 8,251 CPU-seconds to generate (the run of 3 December 2026).
- **QEC, 61.118 h, ×0.0193 the PPM row.** Each lookup table entry is one fan-out merge over up to 2,048 targets. With `walk marks` alone the walk did not fit the machine (stopped at 15 GB after 15,739 s). With `walk loop-runs` as well (a loop whose body makes no call joins its run of statements as one unit, as for Jacinto2026's QEC row) the plan of 3 December 2026 is ready after 1,224 cpu-s (36 forms, 31,513 instances) and applies 2,529,280 units. Generation and the check took 28 minutes at a 6.3 GB heap (a footprint of at most 11 GB), and `--hrs pin` wrote the bound. The fan-out merges replace the PPM row's serial table-bit measurements on the lookup's control, so the QEC row is far below the PPM row, and the System row then charges every round at System durations.
- **System, 403.5 days: Toffolis and table entries at System durations.** The machine is the seven-audit standard's ([Inputs/Standard](../Inputs/Standard/README.md)). The VM checked the listing as a whole and by its gadgets, each at its printed contract.
  - The program is two coset preparations (19,269 s each) and 615 multiplications of 56,623 s: 2 passes × 419 lookup-additions of 67.57 s.
  - A lookup-addition is the 1,024-entry lookup (58.40 s), the 2,092-bit Cuccaro adder (8.89 s) and the unlookup (0.27 s).
  - A lookup entry takes 55.1 ms: its fan-out merge routes the merge ancilla to the entry's targets one after another.
  - An adder cell takes 2.23 ms: the four-T Jones Toffoli helper executes its Clifford quarter rotations, 44 `|Y+>` requests per Toffoli and about 300 surgery steps in series, against the paper's three 5.2-µs steps. The stage requests 1.28·10¹¹ `|Y+>` states in all.
  - Rounds are 500 ns (`local-rounds`): the System options are GE2021's without `pipeline-loops`, which overlapped `powerProductRelease`'s trips so that a record was read 10 µs before its decode completed (VM: RECORD_NOT_READY).
  - The VM run: `FORMALRV_VM_CACHE_LIMIT=256`, `OCAMLRUNPARAM=b,o=20` and the opt-in `FORMALRV_VM_CM_EXPORT_HULL=4096` (classical-memory figures hulled, verdict unaffected); 956 CPU-seconds.

### QEC lowering and the general passes

- **`fuse-fanout` fuses the lookup's table writes.** Each table entry is one ZZ merge on the lookup's control and one multi-target merge, instead of three quarter-rotation merges per bit. The pass takes the row read from its high bit, `(T >> W-1-j) % 2`, and fires only when the targets' family has the ancilla code: hence single-tile blocks for every wire (the same physical qubits per logical qubit as the paper's two-tile patches).
- **The two-tile layout does not admit it.** Under `SurfaceTwoQubit [[338,2,13]]` data blocks the targets' code is not the ancilla's, and a layout giving the lookup output its own family fails on the Cuccaro carry wire, which crosses families.

## Success probability, row by row

`export_hierarchy.exe --expected-attempts . <out.json> FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022`. Each row changes one assumption of the row above.

**The rows take the paper's source success of 1.** The paper takes one run of the noiseless algorithm to succeed: it does not count sampling repeats (html:2220-2222). The rows from "source" down are therefore *conditional* on that success. Lean proves at least 0.9958 for the parsed program at this point, given the facts of the RSA-2048 instance ([Point.lean](../../Semantic/Composition/Point.lean), `bv_source_success_at_assumed`); the rows do not use that bound.

| Row | Λ | Success | Expected attempts | Expected time |
|---|---:|---:|---:|---:|
| Paper's estimate (budget ε = 1/3) |  | 2/3 | 1.50 | 26.6 h |
| Paper's formula, recomputed from its inputs |  | 2/3 | 1.50 | 26.6 h |
| Paper's inputs as a stochastic-fault bound | 0.1022 | 0.8025 | 1.246 | 22.1 h |
| + the paper's source success 1 (not proved) | 0.1022 | 0.9028 | 1.108 | 19.6 h |
| + synthesis error E = 0.00524 | 0.1022 | 0.8981 | 1.113 | 19.7 h |
| + the `.qppm`'s logical measurements and states | 0.1031 | 0.8973 | 1.114 | 19.7 h |
| + idle over the full program's longest path | 0.0296 | 0.9657 | 1.036 | 12.1 h |
| + idle over the PPM program's longest path (with its charged Cliffords) | 18.93 | 6.0·10⁻⁹ | 1.67·10⁸ | 5.3·10¹¹ h |
| + idle over the QEC program's longest path (with its charged Cliffords) | 0.1165 | 0.8854 | 1.13 | 69.0 h |
| + idle over the System row | 17.03 | 4.0·10⁻⁸ | 2.50·10⁷ | 2.8·10⁷ years |

- **Paper's estimate, recomputed exactly.**
  - The paper keeps ε_log + ε_dis + ε_syn ≤ ε = 1/3 (Eq. 10). The terms are:
    - ε_log = Q C P(d) = 25,481 tiles × 1.23·10¹⁰ steps × 3·10⁻¹⁶ = 0.0940;
    - ε_dis = M P_T = 1.49·10¹⁰ × 5.51·10⁻¹³ = 0.0082;
    - ε_syn = ε/3, since synthesis takes its whole share.
  - The product of the three survivals is 0.7987. The paper states only the budget, so its error is written rounded up to a multiple of 1/3, which gives 2/3 exactly.
- **The same inputs as a stochastic-fault bound, ×0.80.** `exp(−Λ)` over the idle and distillation locations, times the synthesis survival 8/9.
- **Source, ×0.89.** The paper's own algorithm success, 1, replaces its synthesis factor. This is an assumption, not a proof.
- **Synthesis.** Every synthesized rotation request has certified error at most 2·10⁻⁹ (`CliffordTSpec.ctEps_le`). The `.qppm` makes 2,619,904 requests, so E ≤ 0.00524. That is far below the paper's ε/3 share: the paper budgets M_R = 12 rotations, while our semiclassical readout synthesizes 2.6 million.
- **The `.qppm`'s locations, ×1.00.** They replace the paper's distillation count:
  - 1.02·10¹³ logical measurements and `|Y+>` preparations at P(13) = 3·10⁻¹⁶ (Λ 0.0031; the paper's Q·C idle covers them);
  - 1.09·10¹⁰ T states at 5.51·10⁻¹³ (Λ 0.0060, against the paper's 0.0082 for 1.49·10¹⁰).
- **Idle over the program's runtime, ×0.93.**
  - The register is 8,461 single-tile blocks for 11.706 h, 8.91·10¹⁴ block-rounds of 400 ns at P(13)/13 (Λ 0.0206).
  - The paper charges 25,481 tiles for 17.7 h (Λ 0.0940).
  - Our logical qubits are fewer than the paper's Q_alg = 12,581 (its unavailable Rust/QIR program), and the program's longest path is shorter.
  - The rows below charge the same blocks for longer runtimes, so they are where success falls.
- **Idle over the PPM and System rows.** The PPM row charges the 8,461 blocks for 3,173.1 h and its fresh ancillas' lifetimes (Λ 18.9 in all); it includes every Clifford gate of the program as a quarter rotation. The System row charges the blocks for 403.5 days, 7.37·10¹⁷ block-rounds (Λ 17.02): exposure grows exponentially once a shot runs past about 24 days at this distance (Λ = 1), since the paper sized d = 13 for a 17.7-hour run. The System row is the selected one; its listing still executes the Jones helpers' Clifford quarter rotations.
