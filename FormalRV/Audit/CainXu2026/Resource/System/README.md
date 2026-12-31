# CainXu2026: system resources

[Resource findings](../README.md) · [Paper guide](../../README.md) · [Inputs and provenance](Full/README.md)

## The program and its listing

The paper folder holds the one Cain–Xu program in four stages, the whole Shor program in each: two coset
preparations, the Hadamards, the modular exponentiation `cxModExp` (606 multiplications, each two multiply-adds
of 418 lookup-additions with the decoded lookup), the inverse Fourier transform `cxIQFT`, the exponent
measurement and the readout. Nothing is pruned or reduced.

| Stage | Gadgets | md5 of the joined text (LF) | Made by |
|---|---|---|---|
| `CainXu2026.prog/` | 63 | `775fc8d0642ff23aca6e11cddb955074` | authored |
| `CainXu2026.qppm/` | 63 | `fe4056ef881c3e63d5d2e3d7c235ca2d` | `prog_passes.exe write` |
| `CainXu2026.qec/` | 73 | `e98613270e3ccba258ae2e9b57f0d62b` (17.8 MB) | `prepare_qec`, LP24 |
| `CainXu2026.sysprog/` | 87 and `program` | `a9731c027573a4318c53add9d0e317c4` (722,082,106 bytes, 7,007,274 lines) | the staged compiler, on the machine of the seven-audit standard |

The commands of each stage are in [Full/README.md](Full/README.md), and
[`../Tools/Reproduce/reproduce.sh`](../Tools/Reproduce/reproduce.sh) runs them and compares every result with
the installed stage. `CainXu2026.sysprog/` is stored with Git LFS (90 members, the largest
210 MB): run `git lfs install` before cloning, or `git lfs pull` after, to get the listing instead of
pointer files.

**One address zone.** Every window of a multiply-add uses the same address zone at `addrZone`
(`define zoneBase(addrZone, wExp, wMul, k) = addrZone`, and the eight zone expressions of `cxLaAt` are
`addrZone`; our decision 2026-10-12). `cxLaAt`'s specification assumes its zone zero and ensures it zero
again, so one zone serves every window. With a zone per window the VM had to cut the loop over the 418 windows
wherever the zone changed LP24 block and walk the lookup's address copies again in each region (over 160
hours in all). The layout still reserves `numWinMul·zoneStride` logical qubits for the zone, of which 84 are
used: every specification that names that region stays true as written.

## How the listing is compiled

The staged compiler of `b18dd39a` (`qec_sys_staged`), the command of `scripts/regenerate_paper_listings.py`
for CainXu2026, run from the repository root, on the machine and system contracts of the seven-audit standard
([`Standard/`](Standard/README.md)):

| Input | md5 (LF) |
|---|---|
| `CainXu2026.qec`, joined | `e98613270e3ccba258ae2e9b57f0d62b` |
| [`Standard/CainXu2026.machine`](Standard/CainXu2026.machine) | `50e3c5dbbe9888076aba7e55125ff926` |
| [`Standard/CainXu2026.sysspec`](Standard/CainXu2026.sysspec) | `db53852b5e23d3a181aed923040b9f82` |
| [`Full/CainXu2026.paper_point.inputs`](Full/CainXu2026.paper_point.inputs) | `55848d9dad49f6a6652e57fc5cde1830` |

Options: `pack-calls, unroll-small, pipeline-loops, colour-rounds, parallel-decode, cat-checks, route-rounds,
trip-clocks, round-major, peel-first, actual-services, layered-rounds, pack-loops, late-items, adaptive-pitch,
independent-trips, fan-ladders, presence-split, dyadic-clocks, min-arms, reserve-maintenance, factory-holds,
distance-loops, call-ranges`, maintenance `background`, `--point` the paper point. Environment:
`SYSC_CLEAN_MEMO=1 SYSC_C5=off FORMALRV_HEAP_BUDGET_MB=8500 OCAMLRUNPARAM=s=8M` (`FORMALRV_JOBS=12` for speed).
837 s on the 32 GB development machine, 10.1 GB of private memory at the peak; the heap budget keeps the collector
ahead of the scheduler's garbage, and `SYSC_C5=off` skips the compiler's own allocation check, which changes no
byte of the listing.

`distance-loops` prints the inverse transform's read gadget so that a rotation's word is read at the distance
between its two wires; `call-ranges` prints `cxIQFT`'s loop over the wires as 11 ranges, on each of which the
read gadget does one thing. Without them the VM walks the transform's 89,940 rotations one by one (about 13
hours). The ranges' cuts (1, 30, 31, 1476, 1506, 2026, 2056, 2057, 2956, 2986) are literals chosen at the paper
point; a compile at another point prints other cuts.

Two contracts are raised above the 4·10^18 ns (127 years) every other contract states (our decision
2026-10-12): `cxModExp` 10^20 ns and `program` 1.01·10^20 ns, because the serial schedule's exponentiation takes
more than 127 years.

What the compiler's report leaves open. These are things the compiler does not prove about its listing; the
VM judges the listing independently of them.

| Report line | Count |
|---|---|
| Templates (`C2`), system calls (`C4`), capacity (`C6`), keeps (`K4`-`K6`), record discipline (`L3`) | no refusal: 7,644 helper checks and 305 merges match LP24; 88 units satisfy the route, request and release judgement; 12,274 segments within every machine service and the live-ancilla budget; 995 decode bands proved, 0 open |
| Loops whose trips may overlap and are not verified (`C6 trips`) | 1,221: `decodedQROMSegCoh` 363, `decQROMWrite` 363, `decQROMCopiesInv` 329, `decQROMCopies` 165, and the program's loop over `i` |
| Ends within their unit's declared span (`C6 spans`) | 6,986,898 proved, 0 not proved, 2 scopes not compared |
| Census entries above the `.qec`'s demand (`L2`) | 44 of 370 (decoded-syndrome entries), 2 compiler-introduced units without a demand |
| Allocation separations (`C5`) | not run (`SYSC_C5=off`) |
| The program's end at the paper point | not evaluated: its span reads a table the point does not give |

The machine file allows 10^12 qubits: it states latencies and permissive capacities and is not a proved paper
machine, so a validation says the listing's accounting is consistent on that machine, and the VM's peak below
is what the program needs.

## The VM's verdict at the paper point

The resource VM of record (`ftq_vm/ocaml/resource_vm.ml`, source sha1 `0a2ebfcc`, cdab305a4), `--json
--validate-resources --provenance --inputs` the paper point, `FORMALRV_VM_ACTUAL_SERVICES=1
FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, judged the installed listing by the program's 18 pieces: statements 1-5,
7 and 8 (`--statement K`) and the eleven statements of `cxIQFT`, which statement 6 calls
(`--statement 6 --inner J`; the plan is `../Tools/Sensitivity/cx_plan.py`). The runtime bound a piece reports is
the program's time at the end of its top-level statement, so the last statement's bound is the program's.
Every piece's `source_record_reads` report is "not checked", with no bit count: a piece walks a part of the
program, whose source records may be written outside it.

**Every piece is `RESOURCE_VALIDATED`, with no gadget contract inferred and no record rewritten before it is read.****

| Quantity | Value |
|---|---|
| Runtime bound (the last statement's) | 141,174,472,738,582,350,950 ns (1,633,964 days, 4,474 years) |
| Peak qubits | 400,371 (in the exponentiation); 211,120 of them data qubits in 40 LP24 blocks |
| Largest reservations over the pieces | 147,837 concurrent gates, 58 decoders, 1 factory, 124,025 bits/µs of classical data, 57 qubits/µs of routing, 172,005 qubits/µs of ancilla bandwidth |
| VM time | 7,167 cpu-seconds, up to 8.3 GB a piece |
| Receipts | [Pieces/](Pieces): `summary.json` and one VM report per piece |

| Piece | What | Runtime bound at its end (ns) | Peak qubits | VM cpu (s) |
|---|---|---:|---:|---:|
| 1 | first coset preparation | 71,667,329,375,967,800 | 400,052 | 326 |
| 2 | second coset preparation | 143,334,658,751,935,600 | 400,052 | 322 |
| 3 | Hadamards | 143,336,882,439,066,070 | 381,355 | 131 |
| 4 | `X(ctrlWire)` | 143,336,882,439,066,110 | 364,000 | 7 |
| 5 | the modular exponentiation `cxModExp` | 141,146,411,598,162,662,750 | 400,371 | 1,382 |
| 6.1 | `cxIQFT` statement 1, wires [0, 1) | 141,174,467,249,861,126,810 | 381,355 | 74 |
| 6.2 | `cxIQFT` statement 2, wires [1, 30) | 141,174,467,249,861,126,810 | 381,355 | 325 |
| 6.3 | `cxIQFT` statement 3, wires [30, 31) | 141,174,467,249,861,126,810 | 381,355 | 99 |
| 6.4 | `cxIQFT` statement 4, wires [31, 1476) | 141,174,467,249,861,126,810 | 381,355 | 403 |
| 6.5 | `cxIQFT` statement 5, wires [1476, 1506) | 141,174,467,249,861,126,810 | 381,355 | 1,371 |
| 6.6 | `cxIQFT` statement 6, wires [1506, 2026) | 141,174,467,249,861,126,810 | 381,355 | 211 |
| 6.7 | `cxIQFT` statement 7, wires [2026, 2056) | 141,174,467,249,861,126,810 | 381,355 | 355 |
| 6.8 | `cxIQFT` statement 8, wires [2056, 2057) | 141,174,467,249,861,126,810 | 381,355 | 109 |
| 6.9 | `cxIQFT` statement 9, wires [2057, 2956) | 141,174,467,249,861,126,810 | 381,355 | 305 |
| 6.10 | `cxIQFT` statement 10, wires [2956, 2986) | 141,174,467,249,861,126,810 | 381,355 | 1,448 |
| 6.11 | `cxIQFT` statement 11, wires [2986, nE) | 141,174,467,249,861,126,810 | 381,355 | 120 |
| 7 | the exponent measurement | 141,174,472,383,033,579,790 | 381,403 | 152 |
| 8 | the final measurement loop | 141,174,472,738,582,350,950 | 372,254 | 24 |

What it says. The compiled schedule meets every contract of the listing and the machine's capacities at the
paper point. The runtime is the bound of this serial LP24 schedule, not the paper's 97 days: the paper's
estimate assumes parallel logical arithmetic (parallel Pauli product measurements on its high-rate blocks) that
this program does not implement ([the gap](../README.md)). One factory in use at a time is the schedule's
seriality in one number; the machine declares 1,160.

The machine-parameter study ([`../Reports/Sensitivity_2026_10_22/`](../Reports/Sensitivity_2026_10_22/README.md))
compiled this program with two differences: its stage had `cuccaroUMA` as before `S-CCX-OPEN`, which leaves the
schedule unchanged (the LP24 lowering had already fused those bodies), and its compiler came before the fix F84
of `b18dd39a`, which makes the final measurement loop 2.14 s shorter. So the study's reference listings, its
baseline `2218f669` on its counterfactual machine and `04a55745` on the committed machine (the machine before the standard, `Full/`), are bounded at
80,178,156,213,617,264,000 ns with the peak of the verdict on that machine, 400,371 qubits.

What the VM reports without enforcing it: no gate without a route and no syndrome left undecoded; 1,062,450,757,632 reads of the lookup table's input register `source c` in `decQROMWrite`, counted as reads of cells no statement writes (the table is an input); record cells written more than once within a frame, first in `synthItemZ21` (a frame sum, not a bound); no record rewritten before it is read. The mode is the resource-only upper bound with `FORMALRV_VM_ACTUAL_SERVICES=1` (a caller is charged the services its callee is measured to use, not the callee's printed contract); each report notes that `--require-specs` would refuse that mode.

## Lean

The source's semantics are proved in [`../../Semantic/`](../../Semantic/README.md); the `.qppm` is pinned to
the pass chain by `Semantic/Compilation/ArtifactIsTheCompilation.lean`. The staged `.qec → .sysprog` compiler
has no end-to-end Lean theorem: the listing's evidence is the compiler's own checks and the VM's verdict above.
