# AliceBob: layer runtimes as longest paths

[Resource findings](../README.md) · [Standard machine](../Inputs/Standard/README.md) · [Validation receipts](../Reports/Validation.md) · [Runtime attribution](../Reports/RUNTIME_ATTRIBUTION.md) · [Guide](../../README.md)

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is planned: its paper, its source program (for the Toffoli census), the timed macros run as one unit (at the prog layer, with the service their Toffolis take), reserved tables, specialized inputs and walk options. How to set these up for a paper: [docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md).

The bound means: the longest path of the stage's dependency graph at the input, every primitive priced by the services, is at most the bound (`FormalRV.Resource.Runtime.longestPath`; [Resource/Runtime](../../../../Resource/Runtime/)). At each layer the primitives are assumptions, priced by that layer's services; the layer below implements them, and its row replaces those prices with its own longest path. `HierarchicalRuntime.lean` reads the files and pins the assumptions, the bounds and the table's exact gaps. Whether the complete stage meets its bound is checked by `compiler/analysis/system_sensitivity/hierarchical_runtime` on a certificate of the exact stage; that program coverage is checked by OCaml, not by the Lean kernel. Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/).

Reproduce from the repository root (OCaml 5.3 on PATH):

```text
dune build --root compiler analysis/system_sensitivity/export_hierarchy.exe
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both <this folder>/<stage>.runtime . FormalRV/Audit/AliceBob/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin <this folder>/<stage>.runtime . FormalRV/Audit/AliceBob/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --expected-attempts . <out.json> FormalRV/Audit/AliceBob/Resource/Runtime/AliceBob
```

`both` plans the stage once, generates the earliest-start certificate, then checks the stored certificate over the same plan with a fresh checker, and writes one report. `pin` writes the checked runtime as the stage's bound and settles the report. `<certificate>` is a file the walk writes and the check reads, kept outside the repository. The reports of both chips were made by the binary with md5 `481f37eb`, which a clean archive of `2b847179d` builds; each records the revision of its run and no uncommitted source. The walks of the repetition-cat chip's stages took 2.4 s (`.prog`), 42 s (`.qppm`) and 3.8 s (`.qec`), at most 0.7 GB.

## The stages

The rows are those of the repetition-cat chip at distance 15 (the paper's 49,649 qubits, 2.67 days), at the point of [`../Inputs/Instance/`](../Inputs/Instance/README.md): 22,658 primes of 20 bits. Each `.runtime` names its stage on its `program` line. The rows of the LDPC-cat chip are [below](#the-ldpc-cat-chip), in files of the stem `AliceBobLdpc`.

| Row | Stage | Where |
|---|---|---|
| `.prog` | the authored program | [`../../AliceBob.prog/`](../../AliceBob.prog) |
| `.qppm` | the measurement-level stage, every Toffoli through one `\|AutoCCZ⟩` (`--accx-open`, the form of the other audits) | [`../../AliceBob.qppm/`](../../AliceBob.qppm) |
| `.qec` | the encoded stage on `RepCat15` blocks, lowered from the cat-form stage [`AliceBobCat.qppm/`](../../AliceBobCat.qppm) (`prepare_qec AliceBob.qppm --opt cat-cells` writes the same file) | [`../../AliceBob.qec/`](../../AliceBob.qec) |
| System | the listing on the machine of the seven-audit standard; the machine and the VM's verdict are in [`../Inputs/Standard/`](../Inputs/Standard/README.md) | [`../../AliceBob.sysprog/`](../../AliceBob.sysprog) |

The `.qppm` and `.qec` rows price two Toffoli forms. The `.qppm` measures products with X and Z letters on a data qubit, which a cat qubit's operations do not; the encoded stage is lowered from the cat-form stage, the same program with its Toffoli and Clifford templates in the forms a cat qubit runs, every Toffoli as the paper's cell (an AND into a clean qubit, `TofAndOpen`; finding A19). The `.qppm` row is the stage the Lean pass chain proves and whose shots line the success hierarchy reads; the `.qec` row is the stage after that selection.

## The table

| Stage | Bound (ns) | Hours | Days | Gap | Cause of the gap | Report |
|---|---:|---:|---:|---:|---|---|
| Paper, one shot (24,926,790,112 cycles of 1 µs) | 24,926,790,112,000 | 6.924 | 0.2885 | | | Eq. `eq:Tshot`, Table `tab:rep_cat_recap` (`05-5_final_count.tex:330-335,543`) |
| `.prog` | 18,753,241,878,000 | 5.209 | 0.2171 | ×0.752 | Toffolis on disjoint qubits run together, and the table writes of a lookup are free | `AliceBob.prog.json` (824,213,094 Toffolis) |
| `.qppm` | 98,920,823,407,000 | 27.478 | 1.1449 | ×5.27 | every CNOT and table write is a chain of joint measurements with their reactions | `AliceBob.qppm.json` |
| `.qec` | 50,216,930,236,000 | 13.949 | 0.5812 | ×0.508 | the lowering selects the paper's cell for every Toffoli and a transversal gate for every CNOT | `AliceBob.qec.json` (`walk loop-runs`) |
| System `D_sys` | 2,025,009,740,062,490 | 562.503 | 23.4376 | ×40.3 | our schedule of the lookups and adders on a finite machine | `AliceBob.system.json` (VM `0a2ebfcc`, `--require-specs`, the machine of the seven-audit standard) |

Each gap is the ratio to the preceding row. Against the paper's shot the rows are ×0.752, ×3.97, ×2.01 and ×81.2. The paper's total, 9.24 shots, is 2.67 days; no row here is a total over shots ([below](#success-probability-row-by-row)).

## Why each row is what it is

- **Paper, 6.924 h a shot.** A sum of calls times durations over the operation rows (`05-5_final_count.tex:306-367`): additions and comparisons at `2n` cadence slots of 21 cycles, 12,287,802,660 cycles (49.3%); lookups at `(2^w − 1)·d + (2^(w−1) − w)·21`, 12,087,931,572 (48.5%); phaseups, 452,833,236 (1.8%); parity-CNOT gates, preparations and measurements, 98,222,644 (0.4%). Register moves and the Fourier readout are left out (`05-5_final_count.tex:369-382`). It is 1.100 s a prime.
- **Program, 5.209 h, ×0.752.** A Toffoli of an addition or of a comparison takes the two cadence slots of its bit, 42 µs; an AND of the power products of a lookup or of a phaseup takes one slot, 21 µs; nothing else takes time. The program's 824,213,094 Toffolis are 302,476,076 of the first kind and 521,737,018 of the second: 6.572 h of Toffoli time, ×0.949 the paper's shot. The program runs every correction and the wider add-backs where the paper counts 756,299,054 Toffoli gates in expectation (findings A2, A10), and runs the Fourier readout (A16); against that, the paper's lookup holds `(2^w − 1)·d` cycles of table-writing surgeries, 945 of the 1,491 cycles of a lookup on six address bits, which are fan-outs here and free. The path is ×0.793 of the Toffoli time: 1.26 Toffolis are in flight on average, where the paper adds its operations one after another. The busiest wire, the top qubit of the address register, is busy 1.626 h (`--hrs busy`). An addition on 34 qubits takes 1,386 µs alone, 33 Toffolis of 42 µs; the paper's `2n` slots give 1,428.
- **PPM, 27.478 h, ×5.27.** In this stage every CNOT of the program is three quarter rotations, each a joint measurement (15 µs, one surgery) through a `|Y+⟩` state, the readout of that state (1 µs) and a frame correction under its outcome (the 10 µs reaction); a table write and a fan-out are joint measurements too. The stage makes 60,401,732,865 joint measurements, 73 a Toffoli, takes 57,929,093,583 `|Y+⟩` states and waits for 131,765,850,555 outcomes. A bit of an adder holds its Toffoli window and 17 such rotations (`gidneyInterior`, `gidneyMeasInteriorRev`): an addition on 34 qubits takes 7,752 µs alone, 235 µs a bit where the program row has 42. The 7 µs production of a `|Y+⟩` state is not what the row waits for: with the state ready at once the same walk gives 26.830 h (a run with `y_state_preparation 0 ns`, not an installed report). The 1,631 wires are busy 12.0 at a time on average, the busiest 3.78 h.
- **QEC, 13.949 h, ×0.508 (×2.68 the program row, ×2.01 the paper's shot).** The encoded stage takes every Toffoli as the paper's cell, an AND into a clean qubit through one `|CCZ⟩` and three `|Y+⟩` states, and its CNOTs, the table writes among them, as transversal gates followed by one round, so the chains of quarter rotations of the row above do not exist in it: 46,541,023,641 merge and round events and 63,710,374,644 decodes, 77 a Toffoli. The gain comes from the encoded operations, not from the cell: the cat-form stage `AliceBobCat.qppm` (md5 `91b71000`) has a longest path of 39.756 h under the PPM services (a run on that text, not an installed report), and the encoded stage is ×0.351 of it. What remains above the paper is the cell: its six merges of 15 rounds each wait for their decode (10 µs), and its two CNOT corrections wait for their records, where the paper prepares the states of a cell ahead, measures several parities in one surgery and chooses the corrections after the fact through Bell pairs. An addition on 34 qubits takes 3,147 µs alone, 95 µs a bit against the paper's 42; a lookup at most 2,840 µs against the paper's 1,491 cycles on six address bits. The blocks are busy 3.0 at a time on average, the busiest 3.57 h.
- **System, 23.44 days, ×40.3.** The listing on [the machine of the standard](../Inputs/Standard/README.md) adds what the encoded program does not price, and orders what its dependency graph leaves unordered: the products of a cell run one after another (546 µs to compute and 378 µs to uncompute a bit, against 95 µs on the QEC path), the power products of a lookup and their release are scheduled in sequence (79.6 ms and 68.0 ms of a lookup's 168.1 ms on six address bits, against at most 2.84 ms on the QEC path), a round takes 1.4 µs with its routes, a `|Y+⟩` state takes 7 µs from a factory, and three factories serve every state. A prime takes 89.37 s; the QEC row is 2.216 s a prime. This is our schedule, not a finding against the paper's durations; with 18 more scheduling options on larger service capacities the same stages give [7.99 days](../Inputs/Counterfactual_services/README.md), ×13.7 the QEC row. The per-gadget figures are in [RUNTIME_ATTRIBUTION](../Reports/RUNTIME_ATTRIBUTION.md).

## The LDPC-cat chip

The same four rows for the chip of the paper's title: the block `[[5045, 1434, 16]]` above repetition blocks of distance 13 (22,593 qubits, 3.14 days), on the stages [`AliceBobLdpc.prog/`](../../AliceBobLdpc.prog), [`AliceBobLdpc.qppm/`](../../AliceBobLdpc.qppm), [`AliceBobLdpc.qec/`](../../AliceBobLdpc.qec) and the listing of [`../Inputs/Standard_ldpc_cat/`](../Inputs/Standard_ldpc_cat/README.md). The files are `AliceBobLdpc.<stage>.services` and `AliceBobLdpc.<stage>.runtime`; the commands are those above with that stem. The walks took 1.9 s, 41 s and 116 s (11.8 GB for the encoded stage).

| Stage | Bound (ns) | Hours | Days | Gap | Cause of the gap | Report |
|---|---:|---:|---:|---:|---|---|
| Paper, one shot (28,227,082,456 cycles of 1 µs) | 28,227,082,456,000 | 7.841 | 0.3267 | | | Eq. `eq:Tshot-ldpc` (`05-6_ldpc_cat.tex:570-585,787-793`) |
| `.prog` | 18,753,241,878,000 | 5.209 | 0.2171 | ×0.664 | the repetition-cat chip's row: one program, the same cadence of 21 cycles; the paper's shot on this chip adds Z-basis measurements and register moves (9.8% of it) | `AliceBobLdpc.prog.json` |
| `.qppm` | 103,478,972,103,000 | 28.744 | 1.1977 | ×5.52 | as on the repetition-cat chip, with a joint measurement of 16 µs for 15 | `AliceBobLdpc.qppm.json` |
| `.qec` | 113,394,521,225,000 | 31.498 | 1.3124 | ×1.096 | every operation on a qubit of the block holds the whole block for 16 rounds, one after the other | `AliceBobLdpc.qec.json` (`walk loop-runs`) |
| System `D_sys` | 999,704,798,731,295 | 277.696 | 11.5707 | ×8.82 | the machine's 3.3 µs round of the block, its decoders and factories, and our schedule of the lookups and adders | `AliceBobLdpc.system.json` (VM `0a2ebfcc`, `--require-specs`) |

Against the paper's shot the rows are ×0.664, ×3.67, ×4.02 and ×35.4.

- **Program, 5.209 h.** The two services are the cadence, `T_cad = max(T_surg^LDPC, 21) = 21` cycles on this chip too (Eq. `eq:Tcad-ldpc`), and the program is the same, so the row is the repetition-cat chip's. The paper's shot is longer on this chip (7.841 h for 6.924 h) because a lookup's surgeries last 16 cycles for 15 and because Z-basis measurements and register moves take 9.8% of it; neither is priced at this layer.
- **PPM, 28.744 h, ×5.52.** The stage is the repetition-cat chip's but for its header. A joint measurement is one surgery involving the block, `T_surg^LDPC = d_LDPC = 16` cycles (`05_ressource-estimation.tex:66-72`); the stage has no layout, so every joint measurement takes that value, as in the paper, where every register is in the block. A single-qubit measurement is priced at one cycle; the paper's 16 cycles for a Z-basis measurement of a qubit of the block are priced at the next layer, which has the layout.
- **QEC, 31.498 h, ×1.096 (×4.02 the paper's shot, ×2.26 the repetition-cat chip's QEC row).** The encoded stage places 1,379 wires on the block and 307 on repetition blocks. In the walk a block is one wire: a covering chain over some rows of the block is followed by 16 rounds of the whole block, so two operations on different logical qubits of the block are ordered. The block is the busiest wire, 22.96 h, 72.9% of the path; the 259 wires are busy 1.63 at a time on average. A prime takes 5.004 s where the repetition-cat chip's stage takes 2.216 s: ComputeExponent 3.746 s (17.5 ms a window), the inverse of ComputeResidue 0.637 s. An addition on the 31 qubits of the register on the block takes 13.57 ms alone, 438 µs a bit, where an addition on 34 qubits on repetition blocks takes 2.95 ms, 87 µs a bit, and the paper's `2n` slots give 1.30 ms; the word of ComputeExponent's lookup takes 16 µs an address value through its one chain. The stage makes 29,684,240,697 merge and round events, 50,932,718,226 decodes and 11,824,196,395 readouts, and takes 824,213,094 `|CCZ⟩` states, the source census. Before any machine is fixed the stage is four times the paper's shot: the paper measures several X-parities in one surgery step and runs its adder cells at the cadence, where this stage's cell makes five or six accesses to the block in sequence. The walk took 116 s and 11.8 GB.
- **System, 11.57 days, ×8.82.** The listing adds the machine: a round of the block takes 3.3 µs where the layer above has 1, a decoder reads the block's 3,611 checks, three factories serve every state, and the power products of a lookup are scheduled in sequence. A prime takes 44.12 s against 5.004 s on the QEC path, the addition on the register 60.7 ms against 13.57 ms ([the point's figures](../Inputs/Standard_ldpc_cat/README.md)).

The values of the two services files that the paper does not state are those of the table [below](#the-services-the-paper-does-not-state), with a rotation's T step of 27 µs (a joint measurement of 16 µs, a readout and the reaction).

## The cut of a stage into units

A walk cuts a stage into units and composes them by the records they read and write. Until 17 November 2026 a finer cut lost dependencies (a source cell stored in one unit and read in another was two records; a unit called under a guard did not wait for the guard's record), and the rows of this folder were below their stages' longest paths: by 6.8% for the program, 2.3% for the two `.qppm` stages and 1.0% for `AliceBob.qec`. The planner keeps those dependencies now ([design note](../../../../../docs/design/HIERARCHICAL_RUNTIME.md), "Known limits", the entry of that date), and the rows above are those of the planner after the change.

Two cuts of one stage still differ, by less and in the other direction: rules of the walk that add dependencies add them by an amount that depends on the cut (the design note lists them), so each cut's row is an upper bound of the stage's longest path. The one plan that would drop a dependency, a record of a gadget that calls itself used on both sides of that call, is refused by the walk, and does not occur here: no gadget of these stages calls itself.

| Stage | The spec as installed (the `timed` macros are units) | The same spec without its `timed` lines (whole gadgets are units) |
|---|---:|---:|
| `AliceBob.qppm` | 98,920,823,407,000 ns (the installed bound) | 98,585,054,505,000 ns, 0.34% below |
| `AliceBobLdpc.qppm` | 103,478,972,103,000 ns (the installed bound) | 103,127,569,181,000 ns, 0.34% below |
| `AliceBob.qec` | 50,216,930,236,000 ns (the installed bound) | 50,207,550,852,000 ns, 0.019% below |
| `AliceBobLdpc.qec` | 113,394,521,225,000 ns (the installed bound; its `timed` lines name no gadget of the stage, whose adders and lookups are clones, so whole gadgets are its units) | with the 17 clones named as units: 113,396,900,315,000 ns, 0.0021% above |

The coarser figures are of runs that are not installed.

## The services the paper does not state

| Layer | Service | Value | Taken from |
|---|---|---:|---|
| `.qppm` | `t_state_preparation` | 21 µs | the standard machine's `\|T⟩` factory, which has the `\|CxCxX⟩` factory's contract; the paper has no `\|T⟩` state and no preparation of the phase gradient (finding A17) |
| `.qppm` | `rotation_t_step` | 26 µs | a joint measurement (15 µs), a readout (1 µs) and the reaction (10 µs), as the other audits compose it |
| `.qec` | `magic_state_production` for a `\|T⟩` state | 21 µs | the same factory; for a `\|CCZ⟩` state the 21 cycles are the paper's |

The other values are the paper's: the 1 µs cycle and the 10 µs reaction time (`05-5_final_count.tex:17-19`), `T_surg = d = 15`, `T_cad = 21`, `T_meas = 1` (`05-5_final_count.tex:307-310`), the factories' 21 and 7 cycles (Table `tab:adder_reference_factories`). At the program layer the two values are the paper's and the charging is ours: both cadence slots of an adder's bit go to the bit's one Toffoli, and every AND of a lookup takes one slot, where the paper's lookup performs 31 of the 57 ANDs on six address bits inside a surgery of 15 cycles. The assumptions marked `OURS` in the three files that carry no value: operations that are free at the program layer, tables that are not instantiated, the per-prime constants reserved as taken, frames and parities as classical work, and a `|Y+⟩` preparation at zero time at the QEC layer (the tool prices no preparation statement there).

## Success probability, row by row

The table of the other audits, for each chip: `export_hierarchy.exe --expected-attempts` on the chip's stem, with the rates of `Shot_count` (`alicebob`, `alicebobldpc`: the values of [`StochasticSuccess`](../../Semantic/Compilation/StochasticSuccess.lean)) and the paper's own model as [`AliceBob.success`](AliceBob.success) and [`AliceBobLdpc.success`](AliceBobLdpc.success). Reports: [`AliceBob.expected_attempts.json`](../Reports/HierarchicalRuntime/AliceBob.expected_attempts.json), [`AliceBobLdpc.expected_attempts.json`](../Reports/HierarchicalRuntime/AliceBobLdpc.expected_attempts.json).

A row's event is one Ekerå–Håstad good pair on the two measured frequency words, with the proved source success 1/8 at the paper's point under the paper's Assumption 2, less the synthesis budget `5·10⁻⁸` of the phase gradient's 25 rotation requests. The paper's rows are per useful sample: it takes nine of them, in 9.24 shots on the repetition-cat chip and 9.60 on the LDPC-cat chip. `Λ` is the budget `Σ n·q/(1 − q)` of the row's locations: the `.qppm`'s 189,119,054,885 logical measurements and `|Y+⟩` preparations, its 824,213,094 CCZ-type states and 2,071 `|T⟩` states, and a cycle of every block of the register in each microsecond of the row's runtime, with the lifetimes of the fresh qubits of the `.qppm` on the PPM row.

Repetition-cat chip (1,686 blocks of `RepCat15`):

| Row | `Λ` | Success of an attempt | Expected attempts | Runtime of an attempt | Expected time |
|---|---:|---:|---:|---:|---:|
| Paper's estimate, a useful sample | | 0.974 | 1.027 | 6.924 h | 7.11 h |
| The paper's locations, the proved source success | 0.0043 | 0.1245 | 8.03 | 6.924 h | 55.6 h |
| The `.qppm`'s counted locations | 0.0026 | 0.1247 | 8.02 | 6.924 h | 55.5 h |
| `.prog` | 0.0022 | 0.1247 | 8.02 | 5.209 h | 41.8 h |
| `.qppm` | 0.0343 | 0.1208 | 8.28 | 27.478 h | 227.5 h |
| `.qec` | 0.0050 | 0.1244 | 8.04 | 13.949 h | 112.2 h |
| System | 0.1797 | 0.1044 | 9.57 | 562.503 h | 5,385.8 h (224.4 days) |

LDPC-cat chip (the block `LdpcCat16w717` and 307 blocks of `RepCat13`):

| Row | `Λ` | Success of an attempt | Expected attempts | Runtime of an attempt | Expected time |
|---|---:|---:|---:|---:|---:|
| Paper's estimate, a useful sample | | 0.938 | 1.066 | 7.841 h | 8.36 h |
| The paper's locations, the proved source success | 0.0426 | 0.1198 | 8.35 | 7.841 h | 65.5 h |
| The `.qppm`'s counted locations | 0.0425 | 0.1198 | 8.35 | 7.841 h | 65.4 h |
| `.prog` | 0.0435 | 0.1197 | 8.36 | 5.209 h | 43.5 h |
| `.qppm` | 2.3880 | 0.0115 | 87.13 | 28.744 h | 2,504.6 h |
| `.qec` | 0.2033 | 0.1020 | 9.80 | 31.498 h | 308.8 h |
| System | 1.6996 | 0.0228 | 43.77 | 277.696 h | 12,155.6 h (506.5 days) |

- **The paper against the source rows.** The paper counts a sample useful with probability 0.99 (Gidney 2025's Assumption 2 and its deviant-sample factor) and needs nine; the rows below it take what is proved for this program, a good pair with probability at least 1/8 a run. The two events are not the same, and no row here is the time of the nine samples.
- **The LDPC-cat chip's PPM row.** Its `Λ` is the fresh qubits of the measurement-level stage: their lifetimes add up to 5.0·10¹⁴ µs on the path, and on this chip a fresh qubit is a repetition block of distance 13, at `4.36·10⁻¹⁵` a cycle where the repetition-cat chip's is `5.25·10⁻¹⁷`. The encoded stage holds no such qubits for that long (0.203).
- **The System rows.** The listing keeps every block for its own time: 0.179 of the repetition-cat chip's 0.180 are its 1,686 blocks over 23.44 days; of the LDPC-cat chip's 1.700, 1.339 are the 307 blocks of distance 13 and 0.348 the block, over 11.57 days (findings A18, A20).
- **In Lean.** The System rows are covered by the budget theorems, which add what the table has no rate for, a `|Y+⟩` state taken from a factory (the paper's `|i⟩`, `9.43·10⁻¹³`, 5,576,140,721 of them on a listing, 0.0053; the table charges a `|Y+⟩` preparation one logical cycle): `Λ ≤ 0.1851`, at least 0.1038 a run and at most 9.64 runs on the repetition-cat chip (`ab_budget`, `success_at_point`, `expected_runs_at_point`); `Λ ≤ 1.7049`, at least 0.0227 and at most 44.06 on the LDPC-cat chip (`ldpc_budget`, `ldpc_success_at_point`, `ldpc_expected_runs_at_point`). By the rounds the LDPC-cat chip's listing runs, 3.3 µs for the block and 1.4 µs for a repetition block, `Λ ≤ 1.0795` and at most 23.59 runs (`ldpc_budget_rounds`). The same bounds hold for the cat-form stages the chips are lowered from, whose count of logical measurements is 204,996,943,247 (`cat_budget`, `ldpc_cat_budget` ≤ 1.7059, `ldpc_cat_budget_rounds` ≤ 1.0804; `cat_success_at_point`, `ldpc_cat_success_at_point`, `ldpc_cat_success_at_point_rounds`).

[`AliceBob.success`](AliceBob.success) states the paper's model in the form the table reads: the effective logical volume `2.68·10¹²` at `p_logical = 7.87·10⁻¹⁶`, 756,299,054 `|CxCxX⟩` states at `2.02·10⁻¹³`, 2,165,507,424 `|i⟩` states at `9.43·10⁻¹³`, the factor 9/9.2 of the nine samples, and an attempt of 24,926,790,112 µs; nine samples in 9.24 shots is 0.974 a shot. [`AliceBobLdpc.success`](AliceBobLdpc.success) does the same for the LDPC-cat chip: the repetition layer's volume `5.4·10¹¹` at `5.67·10⁻¹⁴` (printed as 3.0%), the block's volume `1434 · 28,227,082,456 / 16` at `0.1 · 16 · (29.8 · 5·10⁻⁴)⁸` (printed as 0.98%), the same two factory lines and factor, and an attempt of 28,227,082,456 µs; nine samples in 9.60 shots is 0.938 a shot.

## The QEC walk

Without a walk option the QEC stage is refused:

```text
both alicebob qec: NOT_ESTABLISHED: longest path: parallel plans are composed by their dependencies, not declared
```

The lowering option `grid-layers` writes the grid of a phaseup as a loop over layers around a loop over rows whose binder ends in `__par` (`gridpass_row<k>__par` in `gLoop4Step`, `gUnloop3`, `gUnloop3Step` and `tailAfterPrimes`). The planner walks those gadgets through their loops, and a loop with such a binder is a declared parallel node, which the walker does not take. With `walk loop-runs` a loop whose body makes no call joins its run of statements as one unit, and the rows of a grid are then ordered by their dependencies alone; the result is a checked upper bound (the option's rule in the [design note](../../../../../docs/design/HIERARCHICAL_RUNTIME.md)). The other audits' encoded stages either have no such loop or have it inside a timed macro (`maskedPhaseParity` under `ge2021Unlookup` in GidneyEkera2021 and Zhou2025).
