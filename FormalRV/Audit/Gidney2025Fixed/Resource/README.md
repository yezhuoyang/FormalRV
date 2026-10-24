# Gidney2025Fixed · Resource findings

[Back to the study](../README.md) · [Inputs](Inputs/README.md)

## The point of record: `s = 1`, `d = 27`, inner yoked `d = 13`

| Stage | Artifact | Evidence |
|---|---|---|
| Source | [`Gidney2025Fixed.prog`](../Gidney2025Fixed.prog/sources): `code surface d=27` + `use ../Gidney2025/Gidney2025.prog` | Lean: Gidney2025's parse (`ArtifactIsG25`) |
| Logical | [`Gidney2025Fixed.qppm`](../Gidney2025Fixed.qppm/sources): Gidney2025's `.qppm` after the same `code` line, byte for byte | Lean: Gidney2025's artifact (`artifact_eq`) |
| Code level | [`Gidney2025Fixed.qec`](../Gidney2025Fixed.qec/sources), md5 `b70c1c29…` (joined) | `prepare_qec` below reproduces it byte for byte from the `.qppm` |
| Listing | [`Gidney2025Fixed.sysprog`](../Gidney2025Fixed.sysprog/sources), md5 `2561f8e0…` (joined) | the staged compiler; VM `RESOURCE_VALIDATED` (default mode, `--require-specs`), [`Reports/PointOfRecord/vm.json`](Reports/PointOfRecord/vm.json) |

**Time per run: 2,763,825,129,468,018 ns = 31.99 days** on [`Gidney2025Fixed.machine`](Inputs/Gidney2025Fixed.machine)
at [`Gidney2025Fixed.inputs`](Inputs/Gidney2025Fixed.inputs), peak 2,287,136 qubits. One prime is
55.2 s:

| Part of one prime | Time | Share |
|---|---:|---:|
| loop 1 (506 windowed lookup-additions of the discrete logarithm) | 41.78 s | 75.7% |
| unloop 3 | 9.62 s | 17.4% |
| loop 3 | 2.13 s | 3.9% |
| loop 4 (the accumulator) | 0.63 s | 1.1% |
| loop 2, unloop 2 | 1.05 s | 1.9% |

The 50,064 primes account for 2,763,635,495,231,856 ns; the rest of a run (the exponent's
preparation, the tail, the gradient preparation and the two readouts) for 0.19 ms per prime.

**Logical faults of a run.** The `.qppm`'s printed counts at the point (`export_hierarchy
--state-counts`, joined `.qppm` md5 `d9deeb12…`): `N_L` = 800,418,067,999 logical measurements and
`|Y+>` preparations; 3,186,566,451 CCZ-type states (the VM counts the same number of `|AutoCCZ>`
requests in the listing) and 2,849 `|T>` states. With the idle block-rounds of the run,
`Λ ≤ 0.1263` ([`StochasticSuccess`](../Semantic/Compilation/StochasticSuccess.lean)).

## Step 1: distance alone (`s = 8`)

Gidney2025's own point (21,696 primes, `rsa2048.inputs`) lowered at `d = 27` with inner yoked
distance 13, on a 1.4 M-qubit board by the same rule: **7.506 days per run** (648,480,923,963,676 ns,
VM `RESOURCE_VALIDATED`, strict; peak 1,396,631 qubits;
[`Reports/Steps/1_s8_d27`](Reports/Steps/1_s8_d27)). A run still yields one useful pair with
probability about `1/8`, so nine pairs need about 74 runs, roughly 1.5 years. (This estimate uses
Gidney2025's useful-pair theorem with `Λ ≈ 0.03` at the same rates; the step has no Lean module of
its own.)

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

The compile takes about 16 minutes and 3.8 GB, the VM about 15 minutes and 5.2 GB. The machine
point installer (`point_folder`) does not yet read the machine field `decoder_latency_model`, which
this machine shares with Gidney2025's; the listing is stored as Gidney2025's is, with its machine in
the header, and the verdict beside it in `Reports/PointOfRecord` with the md5s of the listing, the
machine and the inputs it judged (`*.ref.json`, equal to the verdict's own `provenance`). The
verdict's `source` names the compiler's output path; the installed stage folder joins to the same
bytes.
