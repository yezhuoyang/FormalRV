# Validation receipts, 2026-10-17

[Resource findings](../README.md) · [Guide](../../README.md)

Target: [arXiv:2504.08891v2](https://arxiv.org/abs/2504.08891), the RSA-2048 estimate of App. K,
with Gouzien–Sangouard's arithmetic. The audit is incomplete: logical program, small-register
regression, logical and encoded stages and paper model, and a system listing at the monolithic
point (see the end of this file); the network layer is not representable.

| Check | Result and scope |
|---|---|
| `prepare_mapped_qppm.exe FormalRV/Audit/Jacinto2026/Jacinto2026.prog --ccx-open -o OUT.qppm` | Source checks pass; 10 mapped calls inlined (485 source nodes); each Toffoli through one plain `|CCZ⟩`, also the three whose closing quarter a CX on the target cancels (S-CCX-OPEN, 2026-10-21: under `--ccx` those three were seven-`T` bodies, 21 of the stage's 22 `|T>` preparations; the paper injects one regular CCZ state per Toffoli, `appendix_magic_state_v2.tex:38-39`). The driver normalises with the verified pass chain's normaliser (`Canon_emit`) and prints the proved trace-norm row (`within ||Tr_anc(.)||_1 <= E + 2·L`, `Pr[ ehRecoverable(…) ] ≥ (1 − ehTail − 1/2^ehB) − E − L`); `Map_inline` renames a binder only where it would capture a caller's name (none does here). The OCaml driver writes the stored [Jacinto2026.qppm](../../Jacinto2026.qppm/sources) itself (`-o` on the stage folder); joined it is 234,124 bytes, md5 `379891e3340be0d37b569e71c929c804`, and two runs are byte-identical. The step is certified: the inlining is mirrored in Lean and proved sound (`Descent/Passes/MapInline*`, `Compilation/Inlined.inlined_gAt`), and the stage is the pass chain's output on the inlined source (`Compilation/ArtifactIsTheCompilation`, `qppm_kernel_rfl`); finding J8 is closed. |
| Stage folders | Split and joined with the shared readers and writers (`Artifact_io` for the `.qppm` and the listing, `scripts/program_sources.py` `write_program` for the `.qec`); the stored `.qppm`, `.qec` and `.sysprog` stages join to the compiler outputs byte for byte. The `.qec` recipe below, run on the stored `.qppm`, gives the stored `.qec` (792,829 bytes, md5 `0930e6c510f7d20bd6f60510123985b8`, 2026-10-21; the lowering had fused the three former seven-`T` bodies into `|CCZ>` requests already, and the new stage holds the same operations with one fix-up block in another order, 138 lines in `gidneyFirst`, `jcAdder` and `jcUnaryInit`, at the same size). |
| `lake build FormalRV.Targets.Jacinto2026` | Exit 0, 4,294 jobs (2026-10-20). The Lean reader accepts the source; 6 binding gates, 13 paper-model gates, 75 gates of `Semantic/Composition` (the source row `jc_top_semantic` from the contracts `JcContracts`; both contracts proved, the windowed multiplication's `jc_mult_contract` and the coset initialisers' `jc_coset_contracts`, so the row from the `requires` alone, `jc_top_semantic_full`; the lowerings of the adder, lookup, unlookup, lookup addition, passes, multiplication and the coset initialiser's gadgets; the window, pass and multiplication actions and values; the `requires` decoder both ways, including its coset table clauses), 25 of the shared `Lookup` modules (the unary-iteration lookup, the flat sweep, the phase leaf, the unary register, the measured unlookup and the lookup addition `la_mix`, each on every pair of basis labels), 14 of the shared `Arithmetic/MeasuredAdder`, 7 of the shared `Arithmetic/ConstCarry` (the constant-carry chain, the controlled constant adder and the comparator's phase, with their wires untouched elsewhere), 10 of the shared `Preparation/SemiCoset` (one step of the semiclassical coset preparation, the steps composed on label pairs and on words), 10 of the shared `MixAction`/`RecordCovariance`/`MixMargAction` (measuring relabellings, their composition, their marginal action on words, commands that never touch a wire) and 6 of `Semantic/Validation` (the `requires` holds at the monolithic point; the row there, unconditional, `source_row_at_point_full`; the bound there is at least 0.87 at `ehB = 3`) accept with the standard axioms only ([Semantic guide](../../Semantic/README.md#the-success-bound-the-top-row-states)). The `.prog` → `.qppm` step is proved (2026-10-20, 4,871 jobs): 7 gates of `Descent/Passes/MapInline*` (map inlining's soundness `mapInline_gAt`, stated and proved on the canonical path `GAt` with no further `Circ` semantics), 4 of `Descent/Passes/SplitReadoutBudget` and 42 of `Semantic/Compilation` (the inlining of the parsed source and its side conditions, the kernel pins of the stored `.qppm`, the admission `libKP`/`main_admitted`, `artifact_meets_spec_e2e`, the printed row `artifact_meets_printed_spec` with its kernel-checked noise counts and request budget, and `success_at_point`) accept with the standard axioms (4,891 jobs); `scripts/check_duplication.py` passes (all 7 guards). Lake does not track the `.prog` files `prog_env` reads, so after a source change the bindings are elaborated again directly (`lake env lean FormalRV/Audit/Jacinto2026/Semantic/Bindings/Source.lean`: on 2026-10-20, with the top row's spec, its 6 gates accept, `jacinto_definitions` added). On 2026-10-21, with `Semantic/Compilation/SpecText` (5 gates), `Semantic/Compilation/GadgetRows` (7 gates) and `Resource/Logical/ToffoliCount` (34 gates: the parsed program priced at every point; 1,591,270,802 Toffolis at the monolithic point), the target builds with 4,941 jobs and `scripts/check_duplication.py` passes. |
| `qec_sys_staged` on a counterfactual machine (2026-10-21) | The recipe below on the stored `.qec`, with the machine of [Counterfactual_ready_magic](../Inputs/Counterfactual_ready_magic/README.md) (factory and request latency 1,000 ns instead of 109,300 ns): contract 2,916,615,090,839,606 ns (33.76 d), step 5,783,104,108 ns, 1,031 s, 11.6 GB; the VM admits the listing (`RESOURCE_VALIDATED`, peak 22,786,922 qubits, runtime the contract, 999 cpu s, VM source `e2d72522`). A latency of 1 ns is refused (the factory workspace would exceed the ancilla bandwidth). The per-gadget figures are in [RUNTIME_ATTRIBUTION](RUNTIME_ATTRIBUTION.md). |
| `dune exec analysis/system_sensitivity/jacinto_source_cases.exe` (from `compiler/`) | `49776 branch checks pass; 4 negative controls fail as they must`: the adder on all 256 inputs × 16 branches; lookup–add–unlookup steps for 2-bit (`hq` = 2, 1) and 3-bit (`hq` = 3, 2) multiplicand windows, 8 random branches per input; the coset initialiser's state on 400 branches per input. Controls: the carry tail removed, the unlookup's record-parity CZ leaves removed, the coset comparator removed, one bit of the coset table `KC` flipped. The coset constants are given to it by value (`KC`, `KCbar`). |
| `dune exec analysis/system_sensitivity/jacinto_cases.bc` | `jacinto_cases: all checks pass` (published layouts, author and stable arithmetic, the underflow). |
| `export_jacinto.exe ../FormalRV/Audit/Jacinto2026/Resource/Reports/AuthorModel.json` | Regenerates `AuthorModel.json` byte for byte. |
| `point_folder verify FormalRV/Audit/Jacinto2026/Resource/Reports/PaperPoint --root . --paper` | PASS (2026-10-21, after `point_folder install-paper --replace` of the listing recompiled from the S-CCX-OPEN stage): the stored files are consistent and the verdict, `RESOURCE_VALIDATED`, comes from the tree's VM sources ([below](#system-listing-and-vm-verdict)). |
| `export_hierarchy --hrs both` / `--hrs pin` on `Resource/Runtime/Jacinto2026.<stage>.runtime` (2026-10-21) | Program: `ESTABLISHED`, 1,745,982,675,800,000 ns (20.208 d), all 1,591,270,856 census Toffolis scheduled, 630 unit certificates, 3,609 s (planning 3,350 cpu s), 3.4 GB. PPM (`walk marks`, 2026-10-22): `ESTABLISHED`, 149,849,264,450,541,000 ns (1,734.37 d, ×85.8 the program), 154 unit certificates checked, 148,819,495 unit applications with 185,850,651 memo hits, 40,515 s, 10.5 GB, binary MD5 `3837d6e2` from `75641b063`. QEC (`walk loop-runs`, checked beside its generation, 2026-10-22): `ESTABLISHED`, 590,480,569,252,400 ns (6.834 d, ×0.338 the program), all 1,591,270,856 census Toffolis requested as `|CCZ>`, 131 unit certificates checked, 2,573,629,910 unit applications, 42,982 s, 5.9 GB, binary MD5 `3837d6e2` from `75641b063` ([Runtime](../Runtime/README.md#the-qec-row)). |
| `python3 scripts/check_audit_layout.py` | PASS. The checker judges only the folders in its `PAPERS` list; with `Zhou2025` and `Jacinto2026` added for the run it reported PASS for 6 folders with no errors, the paper point included (62 stored verdicts consistent; the recorded verdict is read from [Sensitivity/README.md](../Sensitivity/README.md)). The list is not extended in the repository: the owner rule of 2026-10-11 forbids extending a Python checker, and an OCaml port is the route for new folders. |

## Source counts

These counts are proved on the parsed source in [Logical/ToffoliCount.lean](../Logical/ToffoliCount.lean)
(`steps_at_point`, `coset_at_point`, `jacinto_toffoli_monolithic`: 1,591,270,802 in all, the
comparisons charged in all 28 rounds).

Per lookup–add–unlookup step at `c_pad = 28` (`jL = 2076`), full windows (`w = 10`, `hq = 5`):
lookup 1,022 Toffolis (two 9-level unary iterations), adder 2,075 (`jL − 1` measured ANDs), unlookup
61 (31 for the unary register, 30 for the phase lookup), 3,158 in all; measurements
1,022 + 2,075 + 2,109 = 5,206, the source's `stepRec`. The last multiplicand window has one bit
(`hq = 1`): 62 + 2,075 + 31 = 2,168. Per product-addition 415 × 3,158 + 2,168 = 1,312,738; two
per multiplication and 606 multiplications give **1,591,038,456** Toffolis in the
multiplications. The two coset initialisers add at most 2 × (28 × (2,074 + 2,075) + 1) = 232,346
(the comparison runs only when its measurement gives 1; 174,246 in expectation).

The paper's own formulas: 3,159 per step at `c_pad = 29` × 503,298.64 steps (a real number in the
author code; 504,192 with integer windows) + 2 × 90,277 ≈ 1.590 × 10⁹ (finding J5: App. J states
"on the order of 10¹⁰").

## Encoded stage

```text
prepare_qec OUT.qppm --code surface --distance 35 --requires --opt synth-rotations --opt grid-layers
  --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz --opt fuse-toffoli --opt dead-port-read
  --opt fuse-cx-pair --opt fuse-hcxh --opt reset-read --opt pipeline-carry -o Jacinto2026.qec
```

This is GE2021's recorded recipe without `autoccz` (the paper injects plain CCZ states). With
`pipeline-carry` the lowering is the legacy R1 path, as for GE2021: 15 Hadamard readouts become X
reads with reset (24 guard bodies naming a wire not proved distinct from the reset qubit are kept as
obligations), 113 unproved symbolic operand separations and 147 layout obligations are recorded,
and the result is 792,829 bytes (md5 `0930e6c510f7d20bd6f60510123985b8`, 2026-10-21, from the
S-CCX-OPEN `.qppm`; `d3e2162f1804739f23d82426aca5cb99` on 2026-10-20), stored as
[Jacinto2026.qec](../../Jacinto2026.qec/sources). Four gadgets' `requires` are carried.

The `.qppm` before the certified stage gave 16 X reads (819,162 bytes, md5
`cbea93e5cc8113e29798db0049241d10`). The one lost is `jcMeasureX`'s, the measured unlookup's readout
of the target register (finding J9): the verified normaliser writes its Hadamard's records
`m[6·i]`, …, `m[6·i+5]`, and R1's `reset-read` proves records distinct only by a folded difference,
which a coefficient-first product defeats (`m[i·6+3]` against `m[i·6+2]` passes; checked on a
two-line program). With the constant-difference test of R1's `match_fused` added to `reset-read`,
the fusion returns, but R1's output then also changes for GE2021, Gidney2025, Zhou2025 and
Beverland2022 (their `.qppm` under the same options, 2026-10-20), so the change is not made here.

Without `reset-read` the verified pass chain lowers the program, but the staged system compiler
then refuses at K6 ("P6 keeps the operations") on the lookup's `|CCZ⟩` request. The refusal is not
specific to this program: GE2021's own `unaryQROMSegCoh`, called twice under a two-line wrapper at
`d = 5`, is refused the same way with that recipe, and passes K6 with `reset-read` and
`pipeline-carry`. With `reset-read` but without `pipeline-carry`, the verified chain asks for
`requires` that separate each reset qubit from the wires its correction names; the new gadgets do
not state them yet.

## System listing and VM verdict

`qec_sys_staged Jacinto2026.qec --machine M --maintenance background --point P --opt <GE2021's 25
options, including derive-contracts>,exact-quotients,table-slots`, then `resource_vm LISTING --json
--require-specs --machine M --inputs P` (the mode of GE2021's stored verdicts).

| Stage | Outcome |
|---|---|
| K6 (P6 keeps the operations) | Passes with `reset-read` (previous section); refused without it, also for GE2021's own `unaryQROMSegCoh` under a two-line wrapper. |
| C6 (declared spans) | Passes after the source restructuring described in the [Semantic guide](../../Semantic/README.md) (`SYSC_SPAN_TRACE='*'`: no unproved trip end). |
| L2 (listing demand) | Passes with the opt-in `exact-quotients` rule and `jcAdder`'s `requires` (the register order Y < C < T, stated pairwise because the linear judge combines at most two facts). Without the rule it is refused in `jcAdder`: the adder's wires are the non-affine map `jcTri`, `(1 − i%3)·(tB + i/3) + …`, and both judges kept `(3y + 1)/3` as an atom, so no wire-coincidence presence could be decided. |
| `table-slots` | 25 loops on a bit of `KC` or `KCbar` put in presence form; in the listing the two tables appear only in `case` selectors ([below](#the-coset-constants-as-tables)). |
| All other checks | Pass, at both points below. |

**Small point** (`bits = 4`, `N = 15`, `jL = 7`, `c_pad = 3`, `w_e = w_m = 2`, 2 exponent and 4
multiplicand windows; a `d = 35` machine of 2,000,000 qubits and 4 factories with the monolithic
machine's operation times and unconstrained services). The listing is 12,650,454 bytes (61,592
lines). The VM: **`RESOURCE_VALIDATED`**, peak 113,770 qubits, runtime 899,037,477 ns, 149,494
summary nodes, 342 cpu seconds, 9.9 GB. The maintenance round it derives spans 1,000 ns, the
paper's `t_c = 1 µs` from the chosen operation times ([Inputs](../Inputs/README.md)). This is a
check of the pipeline on the paper's program, not a resource result for the paper.

**Monolithic point** ([Inputs](../Inputs/README.md): `n = 2048`, `c_pad = 28`, `w_e = w_m = 5`,
32,040,090 qubits, 2 factories). From the certified stage (2026-10-21, `qec_sys_staged … --report`,
1,061 s, 14.1 GB) the listing is 11,975,095 bytes (62,157 lines, md5 `fc1ed3ef41942a6721d8f8df737770c1`;
`2938d22b` from the stage of 2026-10-20, which held the same operations in another order), stored as
[Jacinto2026.sysprog](../../Jacinto2026.sysprog/sources) with its point in [PaperPoint](PaperPoint/)
(`point_folder install-paper --replace`). The program contract the compiler derives, a claim the VM
is there to check, is 25,296,124 qubits and 3,214,528,353,010,346 ns (37.2 days; the paper's
monolithic column states 20 d 9 h).

The VM: **`RESOURCE_VALIDATED`**, peak **22,786,922** qubits (the paper's monolithic column:
32,040,090), runtime **3,214,528,353,010,346 ns** (37.2 days, the contract), 325,289 summary
nodes, 1,029 cpu seconds, 12.7 GB (2026-10-21, VM source `0919f047`; the same peak, runtime and
location counts as the listing of 2026-10-20). `point_folder verify
FormalRV/Audit/Jacinto2026/Resource/Reports/PaperPoint --root . --paper` passes. Rerun on 3 November 2026 on the VM of record (`resource_vm.ml` sha1 `070b95d3`, after the #28 fix): the same verdict, peak and runtime, 792 CPU-s, 12 GB footprint, reinstalled by `point_folder install-paper --replace`. The VM before that fix (`4323ff7e`) refused this listing at line 62043, the readout loop after `jcMultiplication`, with `QUBIT_BUSY`, which was [#28](https://github.com/yezhuoyang/FormalRV/issues/28)'s false refusal. Rerun on 6 November 2026 on the VM of record `3e1d8ee4` (the source-record order of #37 and the step-trip placement of #34), as `point_folder` reruns the point: the same verdict, peak and runtime, 809 CPU-s, 12 GB footprint. Its new field `source_record_reads` is "not shown written": at most 2,625,059,092 bits of source records whose write the VM cannot show to come first, none refused. The listing predates the source-record stores of f0391c323. Rerun on 9 November 2026 on the VM of record `0a2ebfcc` (the neutral summary cache), as `point_folder` reruns the point with `OCAMLRUNPARAM=s=8M,o=40` (a memory setting, recorded in `provenance.environment`): the same verdict, peak, runtime and `source_record_reads`, 907 CPU-s, 7.6 GB footprint; the contract of `jcMultiplication` counts 31 instances where it counted 30 (15 symbolic where 14), and the cache counters move by one or two.

The previous listing (from the `.qppm` before the certified stage; 12,774,925 bytes, md5
`997db52a14004fb8783d57136faa7791`) was admitted at the same peak and 2,822,755,148,309,546 ns
(32.7 days). The whole difference is `jcMeasureX`, the unlookup's readout of the target register:
its contract went from 80,990 ns (one X read per wire, in parallel) to 813,762,560 ns (a lattice-
surgery Hadamard per wire), which raises `jcUnlookup` from 460,281,830 ns to 1,237,313,605 ns and
the lookup addition from 5,590,700,403 ns to 6,367,732,178 ns; `jcUnaryDeinit` falls from 59,836,440
ns to 23,186,645 ns (finding J9).

The verdict needed general VM rules, recorded as X7-X15 and Proto F7 in
`docs/design/DECLARED_TRIP_CLOCKS.md`. Each window's semiclassical readout runs `min(x, 31)`
rotations, `x = (m·w_e + i) % nA`, whose lengths are rotation-synthesis words at table-valued
indices: the window loop's step had no closed form, and the VM before these rules walked the 605
windows one by one, keeping every window's records (93 GB and no verdict after 18 hours). Now the
step sums through prefix-sum tables of the synthesis words, and the window loop is cut only where
`min(x, 31)` changes form: windows 0-6 and 405-411 (the window that straddles the two exponent
registers, bits 2025-2029) apart, 7-404 and 412-604 each walked once per parity of `m`.

### The coset constants as tables

The coset initialiser adds `2^r·N mod 2^jL` in round `r`, and which gates it applies depends on
that constant's bits. Written with the constant as an argument, the listing compiled, but the VM
stopped with `ERROR STRUCTURE_LIMIT` ("more than 2000000 distinct summary nodes", 127 cpu seconds,
3.7 GB): it cuts each bit loop into runs of equal bits, about 1,000 for a 2,076-bit constant,
walks every run, and each of the 56 calls (2 initialisers × 28 rounds) has its own constant. With
the limit raised in a scratch run the walk reached 10 million nodes after 897 cpu seconds and
13.5 GB, still in the coset gadgets, and was stopped.

The constants are therefore table inputs, `KC[r]` and `KCbar[r] = 2^jL − KC[r]` (user decision
2026-10-18; the gates are unchanged, see the [Semantic guide](../../Semantic/README.md)), declared
by bound only at the points so that the VM charges each constant-controlled gate as present. That
alone did not suffice: the compiler placed every later time and ancilla address after a
table-guarded gate by its bit (`169790·(KC[r]/2^i % 2) + …`), and the VM refused at once,
"universally bounded table KC cannot provide an exact execution value". The opt-in compiler
option `table-slots` (`docs/design/QEC_TO_SYS_PASSES.md`; `compiler/test/table_slots.ml`) keeps
each such gate's slot whatever the bit, so the tables are read only in `case` selectors, whose
arms the VM charges as alternatives.

### Two VM over-refusals, fixed

Before 2026-10-18 the VM refused the small-point listing twice. Both were widenings made by the
VM's summaries, not defects of the listing; both are fixed in `ftq_vm/ocaml/resource_vm.ml`
(addendum of 2026-10-18 in `docs/design/VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md`: the argument, the
fixtures and the gates, among them GidneyEkera2021's 61 stored verdicts re-executed unchanged).

- `RECORD_NOT_READY` at line 56,046 (in `jcScCtrlAddConst`), "a record bit is read at 836615 ns;
  its write completes at 848255 ns". A coset round's record reads were summarised as one interval
  of about 5.4 million cells, from the gadget's `.qec` records to the records the compiler adds,
  and that interval contained round 0's late measurement `c[rv_ic + 1892]`, which round 1 does not
  read. An earlier version of this file attributed the collision to the compiler's record stride;
  that was wrong. The VM now keeps at most 16 intervals per summary.
- `GADGET_BUDGET`: `jcUnlookup` reserved 119,138 qubits against its derived 70,956. The phase
  lookup's `case` (a leaf or nothing) was placed at its frame's base by its empty arm, so the
  loop's trips were charged as overlapping. The VM now gives an empty arm no span.

### The `exact-quotients` rule

`Sysc_prove.quotient` and `Sysc_lin.exact`, off unless the option is named, so recorded listings are
unchanged: a quotient by a literal `g` of a form whose terms all have coefficients that are
multiples of `g` is `(g·Q + r)/g = Q + r/g`, exact for every integer `Q` and natural `r`; with it
`n % g` for such a form, a product with a factor of constant form, and a truncated subtraction of
two constants are evaluated. `compiler/test/exact_quotients.ml` checks the stride map's images, a
presence decided under parsed `requires` as L2 decides it, and controls (off by default, nothing
decided without the rule, a false quotient and an equal pair never proved), under the prover's
`SYSC_PROVE_CHECK=1` soundness control. With the option off, `dune build @test/runtest` from
`compiler/` has one failure, the pre-existing `pass_state_reset` finding on
`Sysc_schedule.patch_measure` (added 2026-10-14, not part of this change).
