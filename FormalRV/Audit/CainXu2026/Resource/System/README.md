# CainXu2026: system resources

[Resource findings](../README.md) · [Paper guide](../../README.md) · [Inputs and reproduction](Full/README.md)

## The stages

`CainXu2026.prog → CainXu2026.qppm → CainXu2026.qec`, all in the paper folder, all the whole Shor program:
two coset preparations, the Hadamards, `cxModExp`, `cxIQFT`, `cxExpMeasure` and the readout. Nothing is pruned
or reduced.

Since 2026-10-11 the program's lookup is the decoded lookup (`decodedQROMSegCoh` with `decQROMCopies`,
`decQROMCopiesInv`, `decQROMLevel`, `decQROMUnlevel`, `decQROMWrite`), by the owner's decision that there is one
Cain–Xu program and it is this one. The lower stages were regenerated from the source by the OCaml pipeline
(commands in [Full/README.md](Full/README.md)):

| Stage | Gadgets | md5 of the joined stage |
|---|---|---|
| `CainXu2026.prog` | 63 | `c1d7de7a61a6fac44a0f423924de93ba` |
| `CainXu2026.qppm` | 63 | `c87591edd3f874ab7c4ee21da82370f7` |
| `CainXu2026.qec` | 73 | `e0363e2d24492dbb8153ef5f94d96141` (17.8 MB) |

Since 2026-10-20 the installed `.qppm` is `5259c83d` and the `.qec` `befbb061`: with `S-CCX-OPEN` (`docs/design/CCZ_SELECTION_PASS.md` §8.16) each Cuccaro `UMA` of the coset preparations takes one `|CCZ>` state instead of seven `|T>` (owner decision), and only `cuccaroUMA` changes. The compile below read the earlier stages.

**`CainXu2026.sysprog` is not installed in the paper folder.** The installed stages compile to a timed
listing (below); it is a scratch file until the VM has judged it and the owner has agreed to install a
706 MB stage (the stage that stood here until 2026-10-11 was stored through Git LFS; it was the listing of the
earlier unary-lookup program and was removed with it, with the records of milestones M1–M8).

## The compile of the installed stages

2026-10-12, the staged compiler of the shared head (`0255ed21`) with the heap budget that landed the same night
as `ef07b7df`, the Cain–Xu command of `scripts/regenerate_paper_listings.py` (its options, its inputs in `Full/`),
run from the repository root with `FORMALRV_HEAP_BUDGET_MB=8500` on the shared 32 GB development machine. The run
recorded what it read:

| Input | md5 |
|---|---|
| `CainXu2026.qec`, the installed stage, joined | `e0363e2d24492dbb8153ef5f94d96141` |
| `Full/CainXu2026.machine` | `486a36fb68b275f59da283dbbfc23a94` |
| `Full/CainXu2026.sysspec` | `11481faa43663ee09b8469eb56d5fd2a` (the file of that day; with the two runtimes raised on the evening of 2026-10-12 it is `f92f628ce84892a0369c8d2235eb6d93`) |
| `Full/CainXu2026.paper_point.inputs` | `c796337347460e046836e3468dd25c16` |

The listing: 706,115,555 bytes, 7,453,581 lines, md5 `0d49e288a71c4f7ba6664048fd418930`; a second compile of the
same inputs, with the compiler of `b05edd66`, gave the same bytes. Exit 0 in 779 s, peak working set 10.0 GB.

| Compiler stage | Time | Result |
|---|---|---|
| Admission | 1.2 s | passed |
| Expansion | 15.9 s | 73 gadgets |
| Template check | 103.7 s | 7,644 helper checks and 305 merges match LP24; 59 family instances; 14,800 representative alternatives |
| System calls and their check | 15.6 s | 89 units satisfy the route, request and release judgement |
| Address allocation, its keep and its check | 20.8 s | 12,643 separations proved, 32 not proved |
| Scheduler | 229.1 s | 89 units (the program, its gadgets and the helper units the compiler introduces), each kept operation for operation; 12,277 segments within every machine service and the live-ancilla budget |
| Listing checks | 274.5 s | see below |
| Rendering | 85.6 s | 706 MB |

Why it needs the heap budget. Without it the compile was stopped twice by the memory guard, at 11 GB while the fan
ladders were scheduled and at 12 GB in the listing checks. The data were never that large (at most 8 GB right
after a collection); the rest was garbage the collector had not reached. The budget makes a collection whenever
the heap may have passed 8,500 MB (21 of them in this compile, 79 s). The value suits this machine, with about
16 GB free; it is a choice of the run, not part of the recorded command
(`docs/design/QEC_TO_SYS_PASSES.md`, "A heap budget").

What the compiler's own checks leave open, as its report states them. These are things the compiler does not
prove about its listing; the VM judges the listing independently of them.

| Report line | Count | Where |
|---|---|---|
| Loops whose trips may overlap and are not verified (`C6 trips … unverified`) | 1,218, and 34 loops not compared; 1,094,743 trip pairs examined, 0 not proved (that compile's report called the pairs `conflicting trip pairs proved in order`; since `0702a47d` the line reads `trip pairs examined`, and the check lists loops it used to pass over) | `decQROMCopies` 164, `decQROMCopiesInv` 328, `decQROMWrite` 363, `decodedQROMSegCoh` 363 |
| Allocation separations not proved (`C5`) | 32 of 12,675 | `cxIQFTRead` |
| Census entries where the listing does more than the `.qec` demands (`L2`) | 44 of 368 | decoded-syndrome entries of the rotation-synthesis and carry-lookahead gadgets |
| Ends proved within their unit's declared span (`C6 spans`) | 7,433,194, 0 not proved, 2 scopes not compared | |
| The program's end at the paper point | not evaluated | its span reads a table the point does not give |

GidneyEkera2021's title compile reports lines of the same three kinds (2,224 loops unverified, 20 separations
not proved, 37 census entries above the demand). They say what the compiler does not prove; that paper's listing
is validated by the VM.

Two facts that bound what a VM verdict on this listing will mean. The machine file allows 10^12 qubits: it states
latencies and permissive capacities and is not a proved paper machine, so a validation says the listing's
accounting is consistent on that machine, not that the program fits a machine of the paper's size. And the
runtime is the VM's to give: the compiler does not evaluate the program's end at the paper point.

## One address zone (owner decision, 2026-10-12)

The stages in this folder give each of the 418 windows of a multiply-add its own address zone
(`zoneBase(addrZone, wExp, wMul, k) = addrZone + k*zoneStride(wExp, wMul)`: 84 logical qubits a window at the
paper point, 35,112 in all, 24 LP24 blocks). The VM has to cut the loop over the windows wherever the zone
changes block, about 48 regions, and walk the lookup's address copies again in each: 13 minutes a region as
measured on the per-window listing, and the loop over the windows is itself walked 16 times (two multiply-adds
for each class and range of the multiplications), over 160 hours in all. `cxLaAt`'s specification assumes
its zone zero and ensures it zero again, so one zone serves every window. The owner decided that the program
has one zone: `define zoneBase(...) = addrZone`, and the eight zone expressions of `cxLaAt` are `addrZone`;
every other specification names `zoneStride` or the region and stays true as written.

| What | State |
|---|---|
| The one-zone source, `.qppm` and `.qec` | branch `cainxu-one-zone`, commit `9a6f897c`: five files differ from this folder's stages. Joined digests (LF): `.qppm` `66463528d91b81e4f8ccbb1c73e1bccb`, `.qec` `7c6f8b0ad6b35afc553664e28be2eb41`. The same commands reproduce this folder's stages from the unchanged source |
| Why it is not in this folder yet | the Lean chain reads the stages; the lookup-addition row and its geometry are stated for a zone per window and are being restated for one zone. Stages and proof land together; until then the proof in `Semantic/` is the proof of the stages in this folder |
| Its timed listing | staged compile of 2026-10-12 10:26, the command and inputs above, 878 s, exit 0: 706,114,659 bytes, md5 `ec4a7ec0322e5906dbd35568271a2f47`. It differs from the listing of this folder's stages in the eight zone expressions only, and its report has the same open lines (12,643 separations proved and 32 not, in `cxIQFTRead`; program end not evaluated). A scratch file, not installed |

## The VM's verdict at the paper point

2026-10-12, 12:04:26 to 12:52:18. The one-zone listing above, the committed paper-point inputs,
`--validate-resources`, `FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000` (no abstract table
arguments). The run ended by itself with exit code 2:

```
{"status":"ERROR","mode":"resource-only-upper-bound","code":"GADGET_BUDGET",
 "message":"cxModExp runtime: reservation 99553134567845640000 exceeds limit 4000000000000000000",
 "line":7453556,"cpu_seconds":2747.875}
```

Line 7453556 is the program's call of `cxModExp`. 47.9 minutes of wall time, peak working set 8.8 GB. The VM
walked the two coset preparations, the Hadamards and the whole exponentiation: 606 multiplications, each two
multiply-adds of 418 lookup-additions, taken by residue classes and ranges of trips.

What the verdict says. The exponentiation as scheduled is bounded at 9.955·10^19 ns: 1,152,235 days, 3,155
years. Every gadget's contract and the program's give 4·10^18 ns (127 years) as their runtime limit
(`Full/CainXu2026.sysspec`); that number was the largest round one a contract could state, because the VM of
the run and the compiler both read a contract's runtime as a native integer (the VM reads it as a natural of
any size since `f440548b`, the compiler since `f25614a8`). So the refusal is of the runtime, and no
contract could have admitted it. The inverse Fourier transform, the exponent measurement and the program's end
were not reached, and a refusal carries no peak-qubit count.

| What the verdict rests on | State |
|---|---|
| The VM binary | the VM of the shared branch at `eb25d75e`, landed after the run (source digest `c3df7995`; the three VM commits after it give Gidney2025 the same verdict in all 28 fields). Against the VM of that morning it walks a range of trips inside a residue class of an `every` loop (`5a09c933`: the loop shape that stopped the morning's run on the per-window listing, after 2 h 26 min and without a verdict), names a loop symbol by its loop (`a770c572`), keeps the joined result of a one-`case` gadget's arms (`98c0525b`, `b52311e2`), and has a self-check mode that walks every kept result again |
| Its checks before this run | its own suite (3,069 rows and cases), 2,800 corpus pairs and 5,436 randomized listings against the VM before the changes, 1,000 generated listings seven ways, a second session's review. Gidney2025's current point: the recorded runtime and qubit peak, and only the work counters differ with the loop names fresh and with the four changes switched off. GidneyEkera2021: the landed VM's verdict in every field but the work counters |
| On this program's own nesting | the listing from the exponentiation on, cut to 178 arms a ladder, at one multiplication of one window with an 11-trip inverse transform: as built, in self-check mode (no difference reported), with the four changes off, and on the VM without any of the new code, the verdicts are equal in all 18 compared fields (`RESOURCE_VALIDATED` each time; 556, 837, 1,042 and 1,135 cpu-s) |
| Owed | the comparison on the full-size listing; the Lean restatement of the one-zone row |

## The raised limits and the audit in steps (2026-10-12, evening)

The owner decided that the two limits the paper point exceeds are raised. `Full/CainXu2026.sysspec` now gives
`cxModExp` 10^20 ns (about 3,169 years) and the program 1.01·10^20 ns (about 3,200 years); every other contract
keeps 4·10^18 ns. The first number is the VM's bound of the exponentiation (9.955·10^19 ns) with a margin; the
second adds what step 2 below gives for the transform and the measurement (3.5·10^17 ns) and what the reduced
points leave for the preparations (below 10^17 ns), with a margin. They state what the
compiled schedule takes, the serial schedule's 3,155 years and not the paper's 97 days. The refusal above was
under the old limits. The run under the new ones ended on 2026-10-13 with `RESOURCE_VALIDATED`:
[the verdict under the raised limits](#the-verdict-under-the-raised-limits-2026-10-13).

The recipe has two more options (`scripts/regenerate_paper_listings.py`; `docs/design/QEC_TO_SYS_PASSES.md`,
4.6a). `distance-loops` prints the inverse transform's read gadget so that a rotation's word is read at the
distance between its two wires, the last 30 distances in a loop of their own. `call-ranges` prints `cxIQFT`'s
loop over the wires as 11 ranges, on each of which the read gadget does one thing. Without them the VM walks
the transform's rotations one by one, about 13 hours by the VM lane's measurements. With `call-ranges` the
listing is the listing of the paper point: its cuts (1, 30, 31, 1476, 1506, 2026, 2056, 2057, 2956, 2986) are
literals chosen there. It is the same program at every point; a compile at another point prints other cuts.

The audit goes by steps since that evening (owner). A part of the program is compiled as a program of its own,
from the same source with a reduced `main`, and walked at the arguments it has at the paper point; the whole
program is run once at the end.

| Step | Program | Listing | VM at the paper point |
|---|---|---|---|
| 1 | the program up to the end of the exponentiation | the one-zone listing above (`ec4a7ec0…`) | refused at the old limit with the bound 99,553,134,567,845,640,000 ns (the verdict above); with the limit lifted by hand in a copy cut to 200 arms a ladder, `cxModExp` is accepted (a scout, ended in the transform by a halt of the machine); under the raised limit and on all arms it is accepted inside the run of step 4 |
| 2 | `cxIQFT`, `cxExpMeasure` and the final measurement loop, its records from 0 | 679,778,010 bytes, md5 `6554f021436491f0b742e4d770ed1451`, compiled with the two options in 672 s; report without a refusal (L2 66 census entries equal the demand and 10 exceed it, L3 0 open, C6 0 not proved) | on its cut to 200 arms a ladder (a scout): `RESOURCE_VALIDATED`, runtime bound 350,094,495,768,302,000 ns (11.1 years), peak 381,403 qubits, no gadget contract inferred, findings complete; 82 minutes, 4.0 GB |
| 3 | the coset preparations, the Hadamards and `X(ctrlWire)` (the first eight lines of `main`; 16 gadgets) | 338,788,265 bytes, 4,160,620 lines, md5 `2b3d554c7abfaccf1e69d35e9ef9ca82`, compiled by the compiler of `e15bc7af` in 497 s; report without a refusal and with nothing open but the listing-demand entries (allocation check 9,117 separations proved and 0 not proved, L2 56 equal and 7 exceed, L3 0 open, C6 trips 0 not proved and 0 unverified, 14 loops not compared) | `RESOURCE_VALIDATED`, runtime bound 88,819,286,682,647,000 ns (2.8 years), peak 400,052 qubits, no gadget contract inferred, no read before a decode; 15 minutes, 3.8 GB |
| 4 | the whole program under the raised limits, with the two options | 753,251,664 bytes, 7,461,659 lines, md5 `d6405bac9492a6eca4f8d088fbaf2928`, compiled in 1,215 s; report without a refusal (L2 324 equal and 44 exceed, L3 0 open, C6 trips 0 not proved and 1,218 unverified, the figures of the compile above; allocation check not run) | on all arms: `RESOURCE_VALIDATED`, runtime bound 99,992,048,350,300,762,000 ns (3,169 years), peak 400,371 qubits, no gadget contract inferred; 4 h 11 min, 8.7 GB ([the verdict](#the-verdict-under-the-raised-limits-2026-10-13)) |

What these rest on.
- Steps 2 and 4 are compiled from the one-zone stages of branch `cainxu-one-zone`, which are not in this folder
  yet (see above), by builds of the compiler made before `call-ranges` (`362a86e1`) landed, step 2's also before
  `distance-loops` (`2cc8093b`) did. Step 4's listing is reproduced byte for byte by the landed compiler (below);
  step 2's is not reproduced yet.
- The VM is the shared branch's at `3d480de4`.
- A listing cut to 200 arms is another program. Its verdict says that the compiled form is walked to the
  program's end; it gives no figure of the whole listing.
- The parts add up. Step 3's bound, the exponentiation's bound of step 1 and step 2's bound are
  99,992,048,350,296,589,000 ns together, 4,173,000 ns less than the whole program's bound of step 4.
- The compiler's allocation check (C5: no two live ancilla allocations of a unit overlap, at every valuation)
  proves less with the two options. On step 2 it proves 9,078 separations and leaves 119 not proved, 54 in
  `cxIQFT` (its 11 ranges and their frames) and 65 in `cxIQFTRead`, in 905 s; on the whole program without the
  options it left 32 not proved of 12,675 (the 12 its report lists are in `cxIQFTRead`). Its own search for a
  valuation that breaks an open separation, at the paper point, finds none among the 119 (6 to 332 admitted
  valuations for 116 of them, none admitted for 3, where the search says nothing). It is a check of the compiler
  on itself and changes no byte of a listing; step 4's compiles ran with it switched off.

The transform takes the VM 82 minutes on 200 arms and 3 h 15 min on all arms: 186 walks of the read gadget, and
one stretch of 55 minutes in the first long range in which no walk ends. The generated rotation items test the
block of a wire, `(rv_database + w0)/1480`, a floor division of a formal, which keeps the wire concrete and
makes the VM walk an item gadget once per wire (the VM lane's reading of step 2's diagnostics).

## The verdict of the current compiler (2026-10-15)

The verdict of record. The one-zone stage of the verdict below (md5 `7c6f8b0ad6b35afc553664e28be2eb41`), the
committed machine, contracts (`f92f628c…`) and paper point (`c7963373…` as a CRLF checkout), compiled by the
compiler of `7d81cf63` (admission control; the one compiler of the machine-parameter study) with the options
`pack-calls, unroll-small, pipeline-loops, colour-rounds, parallel-decode, cat-checks, route-rounds, trip-clocks,
round-major, peel-first, actual-services, layered-rounds, pack-loops, late-items, adaptive-pitch, independent-trips,
fan-ladders, presence-split, dyadic-clocks, min-arms, reserve-maintenance, factory-holds, distance-loops,
call-ranges` and `SYSC_C5=off`: 902 s, 721,407,516 bytes, 7,007,274 lines, md5 `04a557456948af76f963143f6c6958fa`.
The listing is not installed (721 MB).

The VM (binary md5 `a95c6729`; `--json --validate-resources --inputs` the paper point,
`FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000`) judged it by the program's 18 pieces:
statements 1-5, 7 and 8 (`--statement K`) and the eleven statements of `cxIQFT`, which statement 6 calls
(`--statement 6 --inner J`), three at a time, 72 minutes in all. Every piece is `RESOURCE_VALIDATED`, with no
gadget contract inferred and no record rewritten before it is read.

| Quantity | Value |
|---|---|
| Runtime bound (the last statement's) | 80,178,156,213,617,264,000 ns (927,988 days, 2,541 years) |
| Peak qubits | 400,371 |
| Largest reservations over the pieces | 147,837 concurrent gates, 58 decoders, 1 factory, 172,407 bits/µs classical data, 27,300 qubits/µs routing, 171,997 qubits/µs ancilla |
| One Toffoli step (a `qclaInitG` trip) | 3,497,603,000 ns, as in the listing below |
| One logical CNOT (a `cxCascade` trip) | 985,514,000 ns, as in the listing below |
| Receipts | [Pieces/](Pieces): `summary.json` and one VM report per piece |

The bound is 19.8% below the 3,169 years of the listing below, whose compiler had no admission control; the step
costs are the same. It is the runtime of this serial LP24 schedule, an upper bound, not the paper's 97 days. The
report-only protocol findings are those of the listing below: record overwrites within a frame, and reads of the
lookup table's input register `source c` in `decQROMWrite` (1,062,450,757,632 bits, in the exponentiation).

## The verdict under the raised limits (2026-10-13)

2026-10-13, 05:40:39 to 09:51:38. Step 4's listing (`d6405bac…`, all arms), the committed paper-point inputs,
`--validate-resources`, `FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, as in the run
of 2026-10-12. The run ended by itself with exit code 0:

```
{"status":"RESOURCE_VALIDATED","mode":"resource-only-upper-bound","full_resource_validation":true,
 "allocation_lifetimes":"checked_compositionally","initial_data_qubits":211120,
 "peak_qubits_upper_bound":400371,"runtime_upper_bound_ns":99992048350300762000,
 "inferred_gadget_specs":[],"cpu_seconds":14754.719}
```

4 h 11 min of wall time, peak working set 8.7 GB. The VM walked the whole program: the two coset preparations,
the Hadamards, the exponentiation (2,100 cpu-s), the inverse Fourier transform (11,677 cpu-s, 186 walks of
`cxIQFTRead`), the exponent measurement (130 cpu-s) and the final measurement loop.

What the verdict says. The compiled schedule meets every contract of the listing and the machine's capacities
at the paper point, with a runtime bound of 99,992,048,350,300,762,000 ns (1,157,315 days, 3,169 years) and a
peak of 400,371 qubits; one factory is in use at a time and at most 58 decoders. The bound is 0.44% above the
exponentiation's own bound of 2026-10-12 (438,913,782,455,122,000 ns more: the preparations, the transform and
the measurements) and below both raised limits. It is the runtime of this serial LP24 schedule, an upper
bound, and not the paper's 97 days: the paper's estimate assumes parallel logical arithmetic that this program
does not implement ([the gap](../README.md)).
Against the paper's 97 days the ratio is ×11,931; its decomposition is in [the gap guide](../README.md#the-runtime-against-the-papers-2026-10-13).

| What the verdict rests on | State |
|---|---|
| The listing | step 4's, compiled from the one-zone stage (md5 `7c6f8b0ad6b35afc553664e28be2eb41`, on branch `cainxu-one-zone`, not in this folder; the front end of `e15bc7af` makes the same bytes from the one-zone source), the committed machine, contracts (`f92f628c…`) and paper point, with the options of `scripts/regenerate_paper_listings.py`. First made by a build from before `call-ranges` landed; on 2026-10-13 the compiler of the shared branch at `694a937f` gave the same 753,251,664 bytes (1,303 s), and so did a build of the sources of `0702a47d`, that day's review fixes (the pipeliner's port windows, the trip-order check). The window fix changes 7 port windows of this program, in `synthItemZZ4`, `synthItemZZ6` and `synthItemZZ20`; none bounds a period, so no byte moves |
| The contracts | the two runtimes raised by the owner (above); every other contract as it was |
| The paper point's synthesis tables | as committed that day (md5 `c796337347460e046836e3468dd25c16`): `tSynth` and `synthBits` 94 at depths 4-30 and 0 above. Since 2026-10-18 the point declares the certified words' counts (`ctDepthT`, `ctDepthL`; finding F83 in `docs/design/QEC_TO_SYS_PASSES.md`), and the compiler refuses any other `tSynth`. No listing reads `tSynth` and `synthAnc` is unchanged, so the runtime and the qubits of this verdict do not depend on the correction; the larger `synthBits` widens only the readout gadgets' declared record extents. The listing is not retained, so the verdict has not been re-run at the corrected point |
| The compiler's own checks on this listing | no refusal. Left open by its report: the trip-order check (C6) proves no pair out of order and leaves 1,218 overlapping loops unverified, in the lookup's units (1,220, and 56 loops not compared for 34, with `0702a47d`, which lists the loops the check used to pass over); the listing-demand check (L2) has 44 census entries above the demand and 2 units without one; the allocation check (C5) was off in these compiles and leaves 119 separations not proved on step 2 (above) |
| The VM binary | the VM of the shared branch at `3d480de4` (source digest `a401994b`). The VM lane compared it with the VM of that morning's head (`930c5563`, four VM commits later) and with the VM that landed the same day as `c905a894` (`3bd29f43`) on the pieces that fit beside this run: the exponentiation at 200 arms a ladder and a reduced point, step 2's measurement and final loop at the paper point, step 2's transform at an 11-trip register. Every verdict field and every walk and partition line of the diagnostics is equal. Not compared: the transform's long ranges at the full register, the exponentiation at the paper point |
| The VM's mode | resource-only upper bound with `FORMALRV_VM_ACTUAL_SERVICES=1` (a caller is charged the services its callee is measured to use, not the callee's printed contract), as every Cain–Xu run in this guide. It is not a `--require-specs` verdict; the verdict's own note says that mode would refuse this setting |
| What the VM reports without enforcing | no gate without a route; no syndrome left undecoded (33,864,510,855,979,440 syndrome bits written and decoded); 1,062,450,757,632 reads of the lookup table's input register `source c` in `decQROMWrite` counted as reads of cells no statement writes (the table is an input); record cells written more than once within a frame, first in `synthItemZ21` (a frame sum, not a bound). The same findings as on the reduced points below |
| Owed | the one-zone stages and this listing installed in the paper folder, with the Lean restatement of the one-zone row; the allocation check taught that consecutive ranges are one loop's trips; a run of the head's VM on the whole listing |

## Reduced points that validate

The same listing (md5 `ec4a7ec0…`, all 1,480 arms a ladder), the same VM binary and options, at two points
that are the committed paper point with one loop shortened so that the runtime fits the contract, and with an
inverse transform of 11 trips (`ehL` = 3, `nA` = 8) in both. Both runs ended by themselves with exit code 0.

| Point | Multiplications × windows | Verdict | Peak qubits, upper bound | Runtime, upper bound | Run |
|---|---|---|---|---|---|
| `numWinMul` = 16 | 606 × 16 | `RESOURCE_VALIDATED` | 400,371 | 3,899,511,679,644,338,000 ns | 2,420 s, 9.2 GB |
| `numMults` = 20 | 20 × 418 | `RESOURCE_VALIDATED` | 400,371 | 3,374,447,379,335,458,000 ns | 2,344 s, 9.2 GB |

In both: full resource validation, no gadget contract inferred, 211,120 data qubits (40 LP24 blocks), and as
service reservations at most one factory at a time, 58 decoders, 147,837 parallel gates, 172,407 bits/us of
classical data, 27,300 qubits/us of routing and 171,997 qubits/us of ancilla bandwidth. The report-only
findings are complete: no gate without a route and no syndrome never decoded; records read before their
decode and records overwritten are counted (4.07·10^10 and 8.40·10^13 at the first point).

What these say and do not say. The whole program, with its preparation, the loop over all 606
multiplications, the transform, the measurement, the final loops and the program's own contract, is walked to
a verdict, so nothing in its structure stops the VM; what separates these points from the paper point is the
runtime and the length of the transform. The peak is the same at both points and on listings cut to 200 arms a
ladder, where the same two points validate with the same peak and runtime; the paper point's own peak is not
established by a run that reached the program's end. One factory at a time is the schedule's seriality in one
number: the machine declares 1,160. The layout still reserves an address zone per window although one is used:
418 zones of 84 logical qubits (35,112) are reserved and 84 are used, of the 57,865 the layout spans.

The inverse Fourier transform, for when the walk gets there. It is the textbook transform: 89,940 controlled
rotations with words, each on its own pair of logical qubits, and the VM walks the rotation's items once per
pair: 15.5 s per exponent qubit over the first 43 of 3,029, about 13 hours for the transform. Printed with its
read loop by distance the same statements are walked by ranges of exponent qubits (a hand-printed listing of
that form was tried); the compiler pass that prints it so is not written.

Compile and VM for one verdict: 14.6 minutes and 47.9 minutes.

## History

Until 2026-10-04 this folder described `CainXu2026Kernel.{qppm,qec,sysprog}`: one lookup-addition (`cxLaAt`)
cut out of the `.qppm` by a script, compiled with a scratch compiler fork, and multiplied by the call count.
Those stages were not the program and were deleted on the owner's instruction. Their 186.9 s per
lookup-addition is not comparable with the full program's figures above: the kernel's `.qppm` had also been
rewritten by scratch `.qppm → .qppm` passes (M1–M4) that the canonical compiler does not have.
