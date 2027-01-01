# GidneyEkera2021Fixed: resource findings

[Guide](../README.md) · [Inputs](Inputs/README.md) · [Point of record](Reports/PaperPoint) · [Layer runtimes](Runtime/README.md) · [GE2021's findings](../../GidneyEkera2021/Resource/README.md)

**GE2021's program runs in 4.876 days on a 31.5 M-qubit machine built by GE2021's own rule, and
succeeds with probability at least 0.9423 per run: at most 5.17 days expected.** Every figure below
is a strict VM verdict (`--require-specs`, default mode) or a compiler figure, and the table says
which. All use GE2021's 25 System options. Every step runs on the study's distance-scaled machine
([Inputs](Inputs/README.md)): a decode takes GE2021's 10 µs scaled by `(31/27)³`, 15.136 µs, so a
tile needs two decoders to keep pace, and a factory cycle is `5d = 155 µs`; Lean checks every step's
machine ([`DistanceLaw.lean`](Runtime/DistanceLaw.lean)). All were compiled and judged with the
compiler and VM sources as at 328924f5f (step 1 and the point of record at ae8cf3810). The success
figures use GE2021's laws at the step's distance: per
block-round `0.1·(100p)^{(d+1)/2}`, a logical measurement at `d` block-rounds, the two-level
factory's output error, and the idle locations of every logical qubit for the run's time in 1 µs
rounds.

## The steps

| Step | Distance; windows; gSep; cm | Machine | Per run | Λ | Expected runs | Expected time | Evidence |
|---|---|---|---:|---:|---:|---:|---|
| GE2021 of record | 27; 5, 5; 1,024; 38 | title, 198 × 62, 19.25 M, 28 factories | 14.17 d | 12.03 | 1.7·10⁵ | 6,591 yr | VM; Lean (`GidneyEkera2021 ge_value`) |
| 1. distance 31 | **31**; 5, 5; 1,024; 38 | title rule at `d = 31`, 198 × 62, 25.14 M, two decoders per tile | 16.57 d | 0.142 | 1.16 | 19.2 d | VM ([point](Sensitivity/ge2021_point_d31)); Λ by the rates below, not a Lean theorem |
| 2. small windows, four pieces | 31; **3, 3; 512; 42** | as step 1 | 8.35 d | | | | compiler; the VM refuses it (`classical_data_bandwidth: reservation 23777280 exceeds limit 23569920`) |
| 3. + `reset-read-linear` | as step 2 | as step 1 | 6.58 d | | | | compiler; the VM refuses it (`classical_data_bandwidth: reservation 23960940 exceeds limit 23569920`) |
| 4a. eight pieces | 31; 3, 3; **256; 44** | 240 × 62, 30.47 M, 28 factories | 6.93 d | | | | compiler (28 factories run seven pieces at once); the VM refuses it (`classical_data_bandwidth: reservation 29259415 exceeds limit 28569600`) |
| 4b. + 36 factories | as 4a | 240 × 62, **36** factories | 4.876 d | | | | compiler; the VM refuses it (`classical_data_bandwidth: reservation 29359255 exceeds limit 28569600`) |
| **4c. point of record** | as 4a | **248 × 62, 31.49 M**, 36 factories, two decoders per tile; `classical-headroom=952320` | **4.876 d** | **≤ 0.051** | **≤ 1.0613** | **≤ 5.17 d** | **VM ([PaperPoint](Reports/PaperPoint)); Lean (`success_at_point`)** |

The compile reports, machines, inputs and VM verdicts of steps 2 to 4b are kept in
[`Reports/Steps`](Reports/Steps/README.md). With GE2021's 10 µs decode and one decoder per tile they
scheduled 8.16, 6.46, 6.81 and 4.758 days; the scaled decode adds 1.7% to 2.5% to each, and the
second decoder per tile moves steps 2 and 3 from the decoder limit to the classical one.

Step 4b on the 248-column board without headroom plans more concurrent decoding and needs
30,320,255 bits/µs. Holding the difference to the 240-column board back (`classical-headroom`, the
re-planning rule of GE2021's sensitivity study) gives the 4b schedule, which the 248-column board
holds (29,359,255 of 29,521,920 bits/µs). Holding back only 789,655 bits/µs on the 240-column board
leaves seven pieces at once and 6.81 days. (The 30,320,255 bits/µs and the 6.81 days were measured with
the 10 µs decode; the scaling leaves step 4b's classical reservation unchanged.)

## Where the 4.876 days go

| Part | Time | Share | GE2021 of record |
|---|---:|---:|---|
| Modular exponentiation: 1,414,000 lookup-additions at 276.1 ms, and the window folds | 391,020 s | 92.8% | 506,616 at 2,365 ms (97.9%) |
| — lookup, 64 entries | 119.6 ms | | 1,650.6 ms (1,024 entries) |
| — addition, eight runway pieces of 300 bits in parallel | 125.3 ms | | 384.2 ms (two of 1,062) |
| — unlookup | 29.4 ms | | 329.2 ms |
| Inverse QFT, 3,029 exponent bits | 26,537 s (7.4 h) | 6.3% | 22,617 s (6.3 h) |
| Coset and runway preparation, two calls | 3,727 s | 0.9% | 3,209 s |

The windows trade lookup size against the number of lookup-additions: `2·⌈3029/wExp⌉·⌈vwWidth/wMul⌉`
additions of a `2^(wExp+wMul)`-entry lookup. GE2021's estimator times a lookup entry at `d/2`
cycles (13.5 µs). The compiled lookup costs 1.9 ms per entry at `d = 31` (merges, decodes and the
uncomputation of every unary-iteration node, and the leaf's write of 2,048 targets), so the
estimator's optimum (5, 5) is far from the compiled one. In GE2021's own model the GidneyEkera2021Fixed point is
faster as well: its program-layer longest path is 2.80 h, against GE2021's 4.98 h
([layer runtimes](Runtime/README.md)).

The adder pitch is 118.6 µs (MAJ) and 295.4 µs (UMA) per bit at `d = 31`, against the estimator's
10 µs reaction. Only parallel runway pieces shorten it. Eight pieces are what the requires' padding
clause admits at `cm = 44` (it holds to `ehB = 9`), and what the machine's decoders, classical
bandwidth and factories admit at 248 columns.

## The lowering rule `reset-read-linear` (finding J9)

GE2021's unlookup reads each of its 2,048 output bits in the X basis: `H`, a Z readout, and a flip.
The `.qec` lowering has a rule for exactly that (`reset-read`: one transversal X readout and a
reset). The canonical `.qppm` writes the `H`'s quarter-rotation records `m[6·i]` to `m[6·i+5]`,
and R1 told two records apart only by a folded positive difference, so the rule never fired. Every
bit then took three `|Y+>` quarter rotations, each a merge holding a `|Y+>` factory's workspace;
the loop ran at a 51 µs pitch, limited by the live-qubit room. The new opt-in rule (`prepare_qec
--opt reset-read-linear`; `compiler/lib/qppm_to_qec/rules/rules1.ml`, `match_reset_read`) tells two
records apart by a nonzero constant difference of their index polynomials (`Measurement_lowering.const_diff`), as
R1's CX fusions and the verified chain's `Lower_fuse.separated` already do. It applies to one loop,
`ge2021UnlookPhaseup`'s, and adds no unproved side condition (its guarded body is empty; the six
reported by `prepare_qec` are GE2021's own). The unlookup drops from 138 to 30 ms. It is off by
default because it changes R1's output wherever it applies: GE2021, Gidney2025, Zhou2025 and
Beverland2022 would gain the same readouts (their owners' decision). Test:
`compiler/test/qppm_to_qec/reset_read_linear.ml`.

## The success bound at the point of record

`Semantic/Compilation/StochasticSuccess.lean`, with the locations as stated inputs:

| Locations | Count | Rate | Λ |
|---|---:|---:|---:|
| block-rounds: 10,283 blocks × ⌈421,284,068,022,944 ns / 1 µs⌉ | 4,332,064,071,480,509 | 10⁻¹⁷ | 0.04332 |
| CCZ-type and `|T>` states (`N_T` printed in the `.qppm` at the point) | 6,933,658,065 | 1.02·10⁻¹² | 0.00707 |
| logical measurements and `|Y+>` (`N_L`) | 1,930,183,217,726 | 31·10⁻¹⁷ | 0.00060 |
| **Λ** | | | **0.05099 ≤ 0.050992** |

Noiseless bound `1 − ehTail − 2⁻⁸ − E ≥ 0.9916`, with `E ≤ 3029·3·(29·10⁻⁹ + 2⁻²⁸) ≈ 2.97·10⁻⁴`
proved from the certified Clifford+T policy. Success ≥ `exp(−0.050992)·0.9916 ≥ 0.9423`; at most 1.0613
runs; at most 4.876 × 1.0613 = **5.175 days**. The listing's own round is 1,075 ns, so counting
1 µs rounds over-counts the idle locations.

## Open and limits

- **The machine is ours.** It is GE2021's per-tile rule, but at 248 × 62 tiles, 36 factories and two
  decoders per tile, not the paper's 198 × 62, 28 and one. On the title board re-derived at `d = 31`,
  the VM refuses the faster points (step 2), and GE2021's own point takes 16.57 days.
- **Decoders and reaction.** A decode of 15.136 µs, two decoders per tile keeping pace with its
  tile's syndrome (960 bits/µs each), is GE2021's 10 µs reaction scaled with the cube of the
  distance: conservative against parallel decoder hardware (linear growth gives 11.48 µs), not
  demonstrated hardware. Lean checks that every machine of the study follows the scaling
  (`Runtime/DistanceLaw.lean`); the scaling law itself is the assumption.
- **The rates are a model.** `0.1·(100p)^{(d+1)/2}` at `p = 10⁻³` and the two-level factory are
  GE2021's laws. The bound is conditional on independent stochastic faults at these rates, as in
  every audit.
- **The compiler is not optimal.** The adder pitch and the lookup's 1.9 ms per entry are this
  compiler's (GE2021's gaps T1–T20 still apply). A better schedule only shortens the run.
- **Not covered by Lean:** the listing's timing (the VM's), the `.qec` lowering (R1, as for GE2021),
  and the location counts in the budget.

## Reproduce

From the repository root, with the compiler and VM built (`compiler/`: `dune build bin/prepare_qec.exe
bin/qec_sys_staged.exe analysis/system_sensitivity/prepare_mapped_qppm.exe`; `ftq_vm/ocaml`:
`dune build`). `join` writes a stage folder as one file (`scripts/program_sources.py`).

```text
prepare_mapped_qppm.exe FormalRV/Audit/GidneyEkera2021Fixed/GE2021Fixed.prog --accx-open -o GE2021Fixed.qppm
prepare_qec.exe GE2021Fixed.qppm --code surface --distance 31 --requires --opt synth-rotations --opt grid-layers \
  --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz --opt fuse-toffoli --opt dead-port-read \
  --opt fuse-cx-pair --opt reset-read --opt reset-read-linear --opt fuse-hcxh --opt pipeline-carry --opt autoccz -o GE2021Fixed.qec
SYSC_CLEAN_MEMO=1 FORMALRV_HEAP_BUDGET_MB=8000 qec_sys_staged.exe GE2021Fixed.qec \
  --machine FormalRV/Audit/GidneyEkera2021Fixed/Resource/Inputs/GE2021Fixed.machine --maintenance background \
  --point FormalRV/Audit/GidneyEkera2021Fixed/Resource/Inputs/GE2021Fixed.inputs \
  --opt <the 25 options of Reports/PaperPoint/compile.report.json>,classical-headroom=952320 -o GE2021Fixed.sysprog --report report.json
resource_vm.exe GE2021Fixed.sysprog --json --validate-resources --require-specs --provenance \
  --machine FormalRV/Audit/GidneyEkera2021Fixed/Resource/Inputs/GE2021Fixed.machine --inputs FormalRV/Audit/GidneyEkera2021Fixed/Resource/Inputs/GE2021Fixed.inputs
export_hierarchy.exe --state-counts GE2021Fixed.qppm FormalRV/Audit/GidneyEkera2021Fixed/Resource/Inputs/GE2021Fixed.inputs
```

The `.qppm` is the stage's join, byte for byte. The `.qec` joins to md5 `390c474952283db85a82a6977d416d3b` and
the listing to `de5fdc058734448266856b8e0f40af43`. The compiler of commit `8f4c6c7c9` writes this `.qec`; from
`f0391c323` on, the compiler keeps the outcome of every reset read in a register and writes three more
`source` lines. The System compile takes 1,251 s and 10.9 GB, the
VM 577 s and 6.8 GB. The step-1 point is compiled from `GE2021.qppm` with GE2021's thirteen
`prepare_qec` options at `--distance 31` (md5 `485351fab5f72db40869520816ce6096`) on the title
machine re-derived at `d = 31` ([its folder](Sensitivity/ge2021_point_d31) holds the machine) at
GE2021's execution inputs.
