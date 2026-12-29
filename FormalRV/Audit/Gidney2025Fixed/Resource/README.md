# Gidney2025Fixed · Resource findings

[Back to the study](../README.md) · [Inputs](Inputs/README.md) · [Layer runtimes](Runtime/README.md)

## The point of record: `s = 1`, `d = 27`, inner yoked `d = 13`

| Stage | Artifact | Evidence |
|---|---|---|
| Source | [`Gidney2025Fixed.prog`](../Gidney2025Fixed.prog/sources): `code surface d=27` + `use ../Gidney2025/Gidney2025.prog` | Lean: Gidney2025's parse (`ArtifactIsG25`) |
| Logical | [`Gidney2025Fixed.qppm`](../Gidney2025Fixed.qppm/sources): Gidney2025's `.qppm` after the same `code` line, byte for byte | Lean: Gidney2025's artifact (`artifact_eq`) |
| Code level | [`Gidney2025Fixed.qec`](../Gidney2025Fixed.qec/sources), md5 `b70c1c29…` (joined) | `prepare_qec` below, built at commit `4f6496aa8`, writes it byte for byte from the `.qppm`; the compiler of `dd61f86a9` writes about 900 of its 52,000 lines differently |
| Listing | [`Gidney2025Fixed.sysprog`](../Gidney2025Fixed.sysprog/sources), md5 `9a61c398…` (joined) | the staged compiler; VM `RESOURCE_VALIDATED` (default mode, `--require-specs`), [`Reports/PointOfRecord/vm.json`](Reports/PointOfRecord/vm.json) |

**Time per run: 2,826,285,906,761,919 ns = 32.71 days** on [`Gidney2025Fixed.machine`](Inputs/Gidney2025Fixed.machine)
at [`Gidney2025Fixed.inputs`](Inputs/Gidney2025Fixed.inputs), peak 2,287,136 qubits, 3,735 of 6,748 decoders. One prime is
56.4 s:

| Part of one prime | Time | Share |
|---|---:|---:|
| loop 1 (506 windowed lookup-additions of the discrete logarithm) | 42.60 s | 75.5% |
| unloop 3 | 9.93 s | 17.6% |
| loop 3 | 2.19 s | 3.9% |
| loop 4 (the accumulator) | 0.65 s | 1.1% |
| loop 2, unloop 2 | 1.08 s | 1.9% |

The 50,064 primes account for 2,826,092,612,943,600 ns; the rest of a run (the exponent's
preparation, the tail, the gradient preparation and the two readouts) for 193 s. With the paper's
10 µs decode, 150 µs factories and one decoder per patch the same program ran 31.99 days (55.2 s per
prime): the scaled times cost 2.3%, about 3% in every loop but the first.

**Logical faults of a run.** The `.qppm`'s printed counts at the point (`export_hierarchy
--state-counts`, joined `.qppm` md5 `d9deeb12…`): `N_L` = 800,418,067,999 logical measurements and
`|Y+>` preparations; 3,186,566,451 CCZ-type states (the VM counts the same number of `|AutoCCZ>`
requests in the listing) and 2,849 `|T>` states. With the idle block-rounds of the run,
`Λ ≤ 0.129` ([`StochasticSuccess`](../Semantic/Compilation/StochasticSuccess.lean)).

## Step 1: distance alone (`s = 8`)

Gidney2025's own point at its instance of 2026-10-10 (21,696 primes, now `rsa2048_2026-10-10.inputs`; the audit's instance has 20,980 primes since 2026-11-02) lowered at `d = 27` with inner yoked
distance 13, on a 1.4 M-qubit board by the same rule with the distance-scaled times and two decoders
per patch: **7.711 days per run** (666,196,618,799,541 ns, VM `RESOURCE_VALIDATED`, strict; peak
1,396,631 qubits, 1,973 of 3,100 decoders; 7.506 days with the paper's 10 µs decode and 150 µs
factories;
[`Reports/Steps/1_s8_d27`](Reports/Steps/1_s8_d27)). A run yields one useful sample of the multi-run recovery with
probability about `exp(−0.03) · 0.9249 ≈ 0.90` (`0.9249` at that instance), so nine samples need about 10 runs, roughly 77 days.
(This estimate uses Gidney2025's useful-sample theorem, `PaperPointMultiRun.paper_point_useful_mass`,
with `Λ ≈ 0.03` at the same rates; the step has no Lean module of its own. Until 2 November 2026 it
used the good-pair theorem at `1/8`: 74 runs, roughly 1.6 years.)

## The prime-lane program: `K = 16`

| Stage | Artifact | Evidence |
|---|---|---|
| Source | [`Gidney2025FixedLanes.prog`](../Gidney2025FixedLanes.prog/sources): Gidney2025's gadgets by `use`, the lanes' prime loop (`gL1Core`, `gWin`, `gRestLane`, `gRestL`, `gPrimesL`), `gApproxModexpL` and the top | Lean: the parsed program meets Gidney2025's top row (`Lanes/LaneTop.top_semanticL`) |
| Logical | [`Gidney2025FixedLanes.qppm`](../Gidney2025FixedLanes.qppm/sources) (`prepare_mapped_qppm --accx-open`) | Lean: the pass chain's compilation (`Compilation/LaneArtifact.lane_pins`) |
| Code level | [`Gidney2025FixedLanes.qec`](../Gidney2025FixedLanes.qec/sources), md5 `3c1a5dfc…` (joined) | `prepare_qec` below, built at commit `e69d835f3`, writes it byte for byte; the current compiler does not |
| Listing | not installed: the staged compiler below writes it (md5 `f0183942…`, 7 minutes, 7.2 GB) | **no VM verdict** |

The inputs are [`Gidney2025FixedLanes.inputs`](Inputs/Gidney2025FixedLanes.inputs) and
[`Gidney2025FixedLanes.machine`](Inputs/Gidney2025FixedLanes.machine) (the same instance, the lanes'
layout; [Inputs](Inputs/README.md#the-prime-lane-programs-inputs)), with the study's distance-scaled
times and two decoders per patch. The listing's own schedule is 252,477,446,858,409 ns (2.92 days) per
run (246,674,227,411,424 ns, 2.86 days, with the paper's 10 µs decode, 150 µs factories and one
decoder per patch). That is the compiler's figure, not a verified one: the resource VM's walk of the
full listing needed more than the 24 GB of the machine it was run on (2026-10-24, on the listing
before the times were scaled, stopped at 20 GB three times). Its live memory, about 10 GB at the stop, is held by the
cross-trip checks of `gRestL`'s 16-lane loop (the trips' ports and time windows, and the record
checks), not by garbage. Until a verdict exists the lane program supplies no time per run.

    I=FormalRV/Audit/Gidney2025Fixed/Resource/Inputs
    F=FormalRV/Audit/Gidney2025Fixed
    prepare_qec.exe $F/Gidney2025FixedLanes.qppm --code surface --distance 27 \
      --layout $I/gidney2025fixedlanes.layout --codes-from $I/yoked13_ws.qec $(cat $I/lanes.spec.args) \
      --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
      --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout \
      --opt family-extents --opt gadget-read --opt reset-read --opt merge-phase --opt placed-requires \
      --opt specialize-requires --requires -o Gidney2025FixedLanes.qec
    qec_sys_staged.exe Gidney2025FixedLanes.qec --machine $I/Gidney2025FixedLanes.machine \
      --maintenance background --point $I/Gidney2025FixedLanes.inputs -o Gidney2025FixedLanes.sysprog \
      --report compile.report.json --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,local-rounds,peel-first,program-room,stream-decodes,prompt-releases,frame-order,heavy-route,cell-decode,late-prep,wide-loops,guard-windows,derive-contracts,independent-trips,closed-spans,coarse-footprints,printed-reservations,bounded-peaks,split-hulls,unit-share=16,share-roots=gL1Core+gRestLane+gLoop2+gLoop3+gLoop4+gUnloop3+gUnloop2,maintenance-routing=8000,maintenance-classical=20000,classical-headroom=300000
    OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
      resource_vm.exe Gidney2025FixedLanes.sysprog --json --validate-resources --require-specs --provenance \
      --machine $I/Gidney2025FixedLanes.machine --inputs $I/Gidney2025FixedLanes.inputs

## Reproduce

From the repository root, with the compiler and VM built (`compiler/`, `ftq_vm/ocaml`):

```text
I=FormalRV/Audit/Gidney2025Fixed/Resource/Inputs
prepare_qec.exe FormalRV/Audit/Gidney2025Fixed/Gidney2025Fixed.qppm --code surface --distance 27 \
  --layout $I/gidney2025fixed.layout --codes-from $I/yoked13_ws.qec $(cat $I/spec.args) \
  --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
  --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout \
  --opt family-extents --opt gadget-read --opt reset-read --opt merge-phase --opt placed-requires \
  --requires -o Gidney2025Fixed.qec
qec_sys_staged.exe Gidney2025Fixed.qec --machine $I/Gidney2025Fixed.machine --maintenance background \
  --point $I/Gidney2025Fixed.inputs -o Gidney2025Fixed.sysprog --report compile.report.json \
  --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,local-rounds,peel-first,program-room,stream-decodes,prompt-releases,frame-order,heavy-route,cell-decode,late-prep,wide-loops,guard-windows,derive-contracts,maintenance-routing=8000,maintenance-classical=20000,classical-headroom=300000
OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
  resource_vm.exe FormalRV/Audit/Gidney2025Fixed/Gidney2025Fixed.sysprog --json --validate-resources \
  --require-specs --provenance --machine $I/Gidney2025Fixed.machine --inputs $I/Gidney2025Fixed.inputs
```

The compile takes about 9 minutes and 7.2 GB, the VM about 15 minutes and 5.3 GB. The machine
point installer (`point_folder`) does not yet read the machine field `decoder_latency_model`, which
this machine shares with Gidney2025's; the listing is stored as Gidney2025's is, with its machine in
the header, and the verdict beside it in `Reports/PointOfRecord` with the md5s of the listing, the
machine and the inputs it judged (`*.ref.json`, equal to the verdict's own `provenance`). The
verdict's `source` names the compiler's output path; the installed stage folder joins to the same
bytes.
