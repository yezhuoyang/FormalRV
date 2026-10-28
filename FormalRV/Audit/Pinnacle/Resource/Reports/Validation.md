# Implementation validation — 2026-10-21

## Completion percentage

**Full-stack implementation milestone completion: 50% (4 of 8 complete), as of
28 October 2026; change since the previous report: 0 percentage points (milestone 6 checked at the
assumed point and still open).**
The same eight milestones apply to Pinnacle and Beverland2022. Each completed milestone contributes
12.5 percentage points; partial and open milestones contribute zero.

This measures delivery milestones, not engineering effort, time remaining,
formal-proof coverage or confidence. The first three milestones cover the
current authored implementation and diagnostic compiler stages. They do not
establish complete paper fidelity, which is required by milestones 4 and 5.
Component VM results and equation replay do not close whole-paper milestones.

| Milestone | Status | Evidence or remaining work |
|---|---|---|
| 1. Current parameterized audit source accepted with imports resolved | Complete | Parameterized serial implementation accepted; the optimized paper instance is not yet bound. |
| 2. Whole authored source compiled reproducibly to logical QPPM | Complete | Corrected mapped-call source compiles to the installed 3,799,911-byte stage through the existing logical compiler. |
| 3. Whole logical stage compiled to matching code-family QEC with parser readback | Complete | Corrected-source single-family GB254 QEC passes generation/readback: 55,347,652 bytes in 232.6381575 seconds. Earlier PBC/surgery receipts retain their previous fingerprints. Banked admission remains open. |
| 4. Paper-specific transformations, protocols and architecture implemented | Partial; no completion credit | Partial PBC and native protocols are implemented. The preceding PBC variant has 1,089 static native sites and 1,034 serial merges; full frame elimination, bank admission, packing, shared engine and maintained memory remain open. |
| 5. Concrete target-point inputs and source/layout obligations admitted | Open | Open: concrete optimizer/input tables, machine/factory/error services and remaining source/layout obligations. |
| 6. Complete paper System schedule generated and admitted | Open | Checked at the assumed point, not admitted. The listing checks of a strict compile of the installed listing (`Pinnacle.sysprog`, md5 53198d46), replayed from its dumps (27-28 October 2026; [SystemChecks.log](SystemChecks.log)): C5 84,226 separations proved (133 at the parameter point only), C6 spans 184,880 ends proved, C6 trips 0 not proved, L1 and L3 pass, L2 passes on 89 of 94 units (467 census entries equal the demand, 255 exceed it, 0 not proved). Open: L2 is not checked on 5 units (pnForwardStep, pnReverseStep, pnAccumulate, pnResidueForward, pnPrimeStep) within 900 processor seconds each, and 25 overlapping trip loops are unverified (mostly a callee without a footprint). The point and four raised machine services are ours, not the paper's. |
| 7. Independent resource VM validates the full-paper listing | Complete | The whole-program listing at the assumed point (`Pinnacle.sysprog`, md5 53198d46) is RESOURCE_VALIDATED by the VM (`92ef0525`) in strict `--require-specs` mode: D_sys 423,424,075,527,559,260 ns (13.42 years), peak 83,596 qubits of 86,031 (`Reports/HierarchicalRuntime/Pinnacle.system.json`). Caveats: the point and four raised machine services are ours (milestone 5; Inputs/Assumed gaps 4 and 5), the listing's checks are replayed at that point with L2 on 5 units and 25 trip loops open (milestone 6), and every gadget was scheduled against the first machine and restored from its P6 checkpoint (an upper bound for the raised one). |
| 8. Published resource point reproduced or discrepancy reconciled from the admitted full program | Open | Open: the separate equation replay does not establish a compiler/VM resource comparison. |

The preceding installed-source single-family diagnostic has **51.4% sparse graph selection among counted
lowered protocol sites**, calculated as 942 / (942 + 889). The numerator is
51 dispatched source sites plus 891 fixed sites. Each dispatch counts once;
the 714 residue arms and earlier 65 postpass sites are not additional sites.
This census belongs to that particular artifact; a cloned banked stage or PBC
variant has a different denominator. The denominator counts native graph sites and residual serial merge sites,
without expanding calls or loop trips, and excludes other operation categories.
This is not a percentage of executed operations or complete physical coverage.

Every subsequent progress report should state the current percentage, completed
milestone count, change since the previous report and next open milestone.
Keep the denominator fixed; explain any agreed scope change before rescoring.
A passing component or an optimization within an open milestone can advance
the audit while leaving this coarse percentage unchanged.

## What the current result establishes about the language

| Requirement | Evidence and remaining boundary |
|---|---|
| Parameterized algorithm and addresses | The authored source and whole logical stage use existing syntax. The latest banked run retains all six required generic Jones Processing bounds in all three rounds and reuses preparation on its record-retention retry, then naturally refuses a selected address in `pnLoop1`. No banked QEC is emitted. |
| Paper code families and physical measurements | The actual GB families, checked single-slot protocols and two-slot seed-catalog algebra are represented. Two-slot production matching, cycle-complete admission and System lowering remain unimplemented. |
| Contracts across stages | Readable requirements are carried; the reported rich-predicate projection gaps remain. Successful parsing does not establish complete contract transport. |
| Whole architecture and resources | A complete paper layout, shared engine, maintained memory and machine services are not established. Existing helper fixtures do not demonstrate that every paper feature can yet pass the full compiler/VM chain. |

No new syntax has been required for the implemented pieces. Preparation reuse
avoids the repeated inference, placement and selection in the latest run, but
compiler cost and the remaining selected-address refusal do not
establish that the entire paper is expressible and admitted. Completing milestone 4, then the
concrete input and contract obligations in milestone 5, remains the next test.

## Detailed evidence

### System schedule checks replayed at the assumed point (27-28 October 2026)

The strict compile of the System stage at the assumed point, with the options of the compiler that wrote
the installed listing (`derive-contracts`, `min-arms`, `reuse-instances`), the branch's prover rules as
options and the two check options (`atom-bounds`, `point-checks`), was stopped by a memory watchdog in C6
spans of `pnPrimeStep` after 7.5 hours, when another session's compile left under 3.5 GB free. Before it
stopped it had passed P1-P6 (K6 on every unit, all 94 restored from their P6 checkpoints), C1, C2 and C4,
and written its dumps. `compiler/tools/sysc_listing_replay.ml` ran the rest of the checks from those dumps,
in parts. The commands, binaries and every part's output are in [SystemChecks.log](SystemChecks.log).

* The dumped listing has the installed listing's lines exactly; the installed file adds only the
  writer's layout (blank lines, the `maintenance background` line, specs beside their gadgets).
* C5: 84,226 separations proved, 133 of them at the parameter point only, 0 not proved.
* C6 spans: 184,880 ends proved within their unit's span, 0 not compared, 0 not proved. The trips replay
  does not print how many held at the point only.
* C6 trips: 0 not proved. 25 overlapping loops are unverified: 21 call a callee without a footprint, 4
  have a symbolic length. The strict compile accepts these and lists them; they are open obligations.
* L1: 508 round-helper checks, 154 representative alternatives. L3: 10,799 decode bands tiled exactly by
  writes, 12,852 orderings proved, 0 open, 0 untiled, 0 undecoded.
* L2 (the listing's census at least the .qec's demand): 89 of 94 units checked, 467 entries equal, 255
  exceed, 0 not proved, none decided at the point. Five units are not checked within 900 processor
  seconds each: the .qec census of their loop bodies (`Sysc_prove.sum_range`) does not yet end. L2 is
  not short there; the checker does not scale to them yet.

Getting L2 this far took three general changes (9421783c). An entry whose demand is 0 holds for every
listing; these are 42 of pnLoop1's surgery-round entries. The check option `census-forms` puts both sides
in one form and cancels the summands they share. The listing census is memoized. Together they bring
pnLoop1 from more than 8 hours to 387 s. Evaluating L2 at the point (4437e260) decides nothing here:
pnLoop1 is called at 29,960 table offsets, which `Sysc_box` keeps as a hull.

Milestone 6 stays open until L2 is checked on the five units and the 25 trip loops are compared or
proved apart.

[Paper guide](../../README.md) · [Semantic scope](../../Semantic/README.md) ·
[Sparse QEC evidence](../QEC/README.md)

### Closed-program compiler preparation (19 October 2026)

The opt-in `prepare_qec --closed-program` mode reuses existing conservative
call reachability and source-block handling. It keeps both conditional arms,
guarded bodies, zero-trip loop bodies and recursive dependencies. Original
name/scope admission, the source-file guard and every downstream compiler check
remain active. Default compilation continues to export all declarations; the
option refuses a library without a program body. No program-language syntax
or authored source changes are introduced.

The existing OCaml completeness harness and actual-source census pass in
**7.4170333 seconds**. Pinnacle has **48 declared gadgets, 22 reachable and
26 unused**. The working projection is 3,717,543 bytes; the installed source
remains 3,799,911 bytes. Removed declarations include `gQftMeasure`,
`gidneyCompare` and imported GE arithmetic helpers. All actual `pn*` routines,
`powerProduct`, `powerProductRelease` and `jonesFourT` remain. This census is
not banked QEC admission.

The driver/harness build passes in 10.6493804 seconds. A small existing
`CallLoop.qppm` CLI smoke emits and reads back a 1,684-byte QEC artifact in
0.7758436 seconds, removing only its unused wrapper. Independent code review
finds no blocker; the repository duplication guard passes in 22.9 seconds.
Receipts use `ClosedProgram*` in the existing audit scratch directory.

### Historical closed-program run: selection complete, retention retry interrupted (19 October 2026)

The actual banked compiler run from **`71715a66`**, with the closed-program
implementation in `9487074f`, completes its first whole-program placement in
566.469 CPU seconds and its first complete gadget-selection pass in
**4,592.609 CPU seconds**. The following resolve/allocation attempt ends after
0.657 CPU seconds and triggers the existing retained-source-register retry.
That timing marker does **not** establish successful allocation or admission;
the exact requested source register is not logged.

Both inference attempts complete all three rounds. Every round retains all
**6/6 required generic Jones Processing bounds**: 15 candidates, six refused
Memory upper bounds and nine retained Processing facts, including the three
lower and three strict upper bounds. Complete inference takes 499.125 and
509.875 CPU seconds. The second final-placement attempt is interrupted at
`jonesFourT__jA_ee2db91_jB_ed6a8f9_jTarget_e5fdbb1`, before a second selection pass.

The assistant deliberately stops the run to avoid repeating the completed
preparation while a narrow reuse change is being implemented and tested.
The supervisor records **7,723.1832741 seconds** elapsed, **7,611.453125 CPU
seconds**, peak private memory **3,143,118,848 bytes** and peak working set
**3,124,076,544 bytes**. The original 10,800-second and 4-GiB limits remain
unchanged and neither is reached. This is an assistant-directed early stop,
not a user stop, natural compiler refusal or cap event. There is **no QEC
artifact**, driver readback/admission result, System schedule or VM result.

`PinnacleClosedBanked254.run.json`, `.stop.json`, `.stdout.log` and `.trace.log`
in `compiler/_scratch/audit-continuation-20261017/` retain the exact command,
phase measurements and input fingerprints; [DirectCompiler.log](DirectCompiler.log)
records the durable reproduction receipt. The executable SHA256 remains
`4237b33323901faa428dd3b113a0341ceaadd16b3d7a65c5c6fb4d8271f443b8`.
At this historical checkpoint, preparation reuse was not yet exercised by a
production run. The subsequent result below records its actual behavior while
preserving resolution, allocation and downstream checks.
Concurrent documentation compilation and read-only work are disclosed in the
receipt; timings are diagnostic. Completion remains **37.5% (3/8), change 0 points**.

### Reuse prepared selection during record-retention retries (19 October 2026)

`Lower_passes` now reuses a successful layout preparation and raw selected
instructions within one public compilation. Each retry restores its original
layout-obligation baseline and reruns optional passes, resolution, allocation
and assembly with fresh allocation state. Failed preparation is never cached;
source-record demand and fresh-name counters retain their existing behavior.
The non-layout path is unchanged. No new program-language syntax is introduced.

The driver and two existing regression targets build in **16.8436238 seconds**.
The multi-code suite passes in **1.0679502 seconds**, including exact cached/
uncached output and result ledgers, both C/M source-register retries, symbolic
layout obligations, final refusals, subsequent invocations and ordinary calls.
The reset-read suite passes in **2.573233 seconds**, including both Hadamard
orientations under a layout and exact Chain/R1 output. Its initial added
comparison used a symbolic wire unsupported by R1's layout path; the fixture
now instantiates its sole actual wire (`i=2`) in both backends. Existing symbolic
checks remain unchanged. The corrected test build takes 26.7701859 seconds.

Independent review finds no production correctness blocker. The required
repository duplication guard passes before definitions (27.3 seconds) and
before commit (21.0 seconds). Focused tests establish preserved regression
behavior, not a full-paper resource result or measured production speedup.
The production result below uses the same canonical inputs and options with
the original 10,800-second / 4-GiB budget. Completion remains **37.5% (3/8), delta 0**.

### Latest completed banked run: preparation reused, selected address refused (19 October 2026)

`PinnacleRetentionBanked254` exits naturally with compiler **exit 1** after
**6,700.5601774 wall seconds** and **6,622.359375 sampled CPU seconds**.
Peak private memory is **2,247,397,376 bytes**, and peak working set is
**2,249,211,904 bytes**. Neither the unchanged 10,800-second limit nor the
4-GiB limit is reached; this is not a user stop or assistant-directed stop.
There is **no banked QEC**, driver readback/admission, System schedule or VM result.

The compile-local reuse is observed: one complete inference attempt
(528.797 CPU seconds), one final-placement attempt (570.703), and one
gadget-selection pass (4,489.406). The first resolve/allocation attempt
(0.625 CPU seconds) requests source-register retention. The retry records
`qec reuse selection` (0.000 CPU seconds, 53 allocated words), then runs
resolution/allocation again (0.687 CPU seconds), without repeating inference,
placement or selection. The exact retained-register request is not logged.
The 67 selection `DONE` markers include unresolved operands retained as
`V.Unmapped`; they do not certify that all gadgets or the program were admitted.
The retry reuses that selection and later surfaces its refusal; the cache
neither creates nor repairs the selected-address obligation.

All three generic Jones inference rounds retain **6/6 required Processing
bounds**. Each evaluates 15 candidates, rejects only the six Memory upper
candidates and retains nine facts: the three lower, three non-strict upper and
three strict upper Processing bounds. The final refusal follows
`program → qecEntryContract0 → pnAllPrimes → pnPrimeStep → pnLoop1`:
the compiler cannot establish a single family for a three-arm selected wire
using `pnR`, `pnB` and `pnA`. Its index is
`t = 7 + popc16(qecSpecial19) - 2`, with threshold selectors 7 and 13 and
addresses `pnR+t`, `pnB+t-7` and `pnA+(t-13)`. This is shorthand for the
expanded expression retained verbatim in the trace, not an added source
premise or an inferred source error. Generic Jones bound propagation succeeds;
the run leaves this selected-address obligation unresolved. The focused fix
below addresses that exact operand, but has not been tried in a full retry.

Launch commit **`abb7a18e`** contains implementation **`05a15d4c`**. The
executable SHA256 stays
`e7a566d6bc611e01a77117486f8b844bf6d97ec7a7b2bdb221bc7fb5825a8171`.
Canonical source, catalog and layout hashes are unchanged; the exact command,
hashes and phase accounting are in [DirectCompiler.log](DirectCompiler.log)
and scratch `PinnacleRetentionBanked254.run.json`, `.stdout.log` and `.trace.log`.
The parallel `BeverlandLongCanon` production run and documentation/read-only
work are disclosed. No OCaml rebuild, test or production dependency change
occurred after launch; later documentation commits do not change provenance.
Timings are diagnostic, not a controlled speed comparison. Completion remains
**37.5% (3/8), change 0 percentage points**; whole-paper milestones 4–8 remain open.

### Direct selected-address proof fallback (19 October 2026)

After the production refusal above, `Code_layout.resolve` now tries the
existing bounded `finite=true` proof policy only when its ordinary family
search fails. This applies to **all direct `Code_layout.resolve` callers**,
including Chain and R1 operand selection. Whole-footprint classification
through `family_of` / `inside_term_by_facts` retains its original policy.
There is no Nat rule, authored-source, program-stage or syntax change.

The existing source-reader route extracts exactly one matching `pnLoop1`
popcount access, with its three actual loop binders and **82 scoped facts**;
it does not reconstruct the failing address or add paper assumptions. The
ordinary lower bound passes and the ordinary strict upper bound fails. Both
bounds pass with the existing finite proof policy, including the strict upper
in 0.141 CPU seconds. Direct resolution and the Chain/R1 selectors agree on
Processing coordinates. A bank ending before the lookup and missing geometry
both refuse. These are operand-membership/selector regressions using the
existing test families, not complete GB254 lowering or paper admission.

The source regression passes with **exit 0 in 21.748052 wall seconds**,
20.296875 sampled CPU seconds and 210,194,432 bytes sampled peak working set.
The existing multi-code suite passes with **exit 0 in 0.5207231 seconds**,
including 39 refusal controls, 17 resolver context/operand controls and retained
C/M retry comparisons. Both remain below their 180-second / 4-GiB limits;
resource samples are taken every 500 ms. The preceding proof-only comparison
also passes in 5.7574465 seconds; it did not yet test production resolution.

The build command is
`opam exec --switch=default -- dune build --root compiler --build-dir _build_audit_fullstack_20261018 -j 2 test/multicode_layout.exe`.
From the isolated repository root, the two final commands are:

```text
compiler/_build_audit_fullstack_20261018/default/test/multicode_layout.exe --pinnacle-selector FormalRV/Audit/Pinnacle/Pinnacle.qppm pnLoop1
compiler/_build_audit_fullstack_20261018/default/test/multicode_layout.exe
```

The final test executable SHA256 is
`4d39be82bfb7441c113e841b0dfd94197af7e285e821ce4204a2fc2bd6c688b6`.
Independent review finds no blocker, and the precommit duplication guard
passes all ten categories in 21.0 seconds. A subsequent comment-only wording
change does not alter the tested executable.
Scratch receipts use `PinnacleSelectedPopcount{Baseline,Source,Suite}.run.json`
and matching stdout/stderr logs, with build logs `PinnacleSelectedPopcountBuild.log`
and `PinnacleSelectedPopcountFinalBuild.log`. Exact source/test hashes and
commands are retained in [DirectCompiler.log](DirectCompiler.log). The canonical
3,799,911-byte input is unchanged. At that focused-test checkpoint no full banked retry had run with this fix;
the subsequent running attempt is recorded below. Completion
remains **37.5% (3/8), change 0 percentage points**.

### Completed banked retry with selected-address fallback (19 October 2026)

`PinnacleFiniteBanked254` starts at 07:20:09 Pacific from committed source
`93d4b5b725109ec1a242f45b28aac514a5491ae4`. The production-driver build passes
in 18.2518237 seconds; its SHA256 is
`c50d97b30a364e61450ec1d97844a29e471dbf56e89e9d6642c9a76278c15009`.
It uses the same canonical 3,799,911-byte QPPM, catalog, layout and options,
with unchanged 10,800-second / 4-GiB caps. The new output/receipt prefix is
`compiler/_scratch/audit-continuation-20261017/PinnacleFiniteBanked254`.
At the 07:55 Pacific checkpoint, initial clone assignment (560.219 CPU seconds),
clone-demand collection (400.563), complete inference (495.656) and final placement
(560.563) have finished. All three Jones rounds retain all six required Processing
bounds. At that checkpoint gadget selection is running with no QEC artifact,
admission, System schedule or VM result. A subsequent observation at 3,408 elapsed
seconds (3,357.578125 sampled CPU seconds) reaches `pnPrimeStep`, after
`pnLoop1`, `pnForwardStep`, `pnResidueForward`, `pnReverseStep`,
`pnResidueReverse` and `pnAccumulate` selection markers. The last two phases
take 23.906 and 214.531 CPU seconds. These markers may retain unresolved
operands for allocation; they do not establish admission.

The executable and paper inputs are frozen. Subsequent source edits and the
separate `general_code` test-only build for Beverland's two-qubit constructor
are concurrent. Later Beverland specialization runs and call-site inference work
also occur concurrently. The separate Beverland production build at `ebba0820`
takes 41.5391471 seconds, followed by its full-source attempts; none relinks
the running Pinnacle driver. Exact run provenance
is the launch revision and hashes, not the later working-tree state. Timings
are diagnostic. Completion remains **37.5% (3/8), change 0 percentage points**.

The attempt subsequently exits naturally with **exit 1 after 4,231.1891729 wall
seconds**, 4,167.1875 sampled CPU seconds, 2,476,941,312 bytes peak private memory
and 2,468,003,840 bytes peak working set. Neither limit is reached. The executable
hash remains unchanged, both compiler and supervisor have ended, and no QEC,
System or VM artifact is emitted. The complete selection phase takes 1,795.984
CPU seconds; its successful phase return does not imply placement admission.
The allocation retry reuses selection in 0 CPU seconds (36 allocated words).

The first reported refusal now follows
`program -> qecEntryContract0 -> pnAllPrimes -> pnPrimeStep -> pnResidueForward
-> pnForwardStep -> cxCascade__tBase_e7f9684`: the allocator cannot establish one
code family for `cBase + qecSpecial155`. This moves beyond the prior `pnLoop1`
selected-address refusal. It does not establish that every later obligation is
resolved. The exact trace and finalized receipt remain at the same scratch prefix.
No unchanged retry is started; the next step is to inspect that helper's actual
call bounds using existing compiler analysis. Completion remains **37.5% (3/8),
change 0 percentage points**.

### Read-only diagnosis of the cascade refusal

The actual `pnForwardStep` call passes
`cBase = pnR + k*w3`, `n = min(w3, ell-k*w3)` and `tBase = pnB+ell+1`.
Its own contract only carries `pnTop <= dim`; the bounds
`j in [2,W3a)` and `k in [0,W3b)` belong to its caller `pnResidueForward`,
where `W3a = W3b = (ell+w3-1)//w3`. In the failed run, `Site_facts` records
zero facts for `pnForwardStep` and two for the failing cascade clone in every
round. The identities of those two facts are not logged.

Static inspection indicates missing caller-range propagation: existing candidate
discovery does not propose the relevant scalar bounds for `k`/`j` under products.
Without the actual caller range, an unconditional cascade endpoint bound need
not hold for arbitrary `k`, even when its body has zero trips. This is not an
observed executed out-of-bounds access. No existing flag restores that missing
caller context, and no new language syntax is indicated.

The existing `multicode_layout.exe --pinnacle-footprint SOURCE CODES LAYOUT
cxCascade__tBase_e7f9684` mode is the next narrow diagnostic route. It has not
been run for this refusal; it exercises production call-footprint analysis, not
full admission. A candidate subsequent repair would infer scoped scalar bounds
such as `j+1 <= W3a` and `k+1 <= W3b` at every actual wrapper call using existing
trip proofs, then reuse later-round endpoint inference. This is an unimplemented
proposal, requiring ownership review before changes. Completion remains
**37.5% (3/8), change 0 percentage points**.

### Caller-range inference for the cascade (19 October 2026)

The existing focused mode
`multicode_layout.exe --pinnacle-footprint SOURCE CODES LAYOUT cxCascade__tBase_e7f9684`
replays the production preparation (entry wrapper, `w1=7`, rotation synthesis,
clone-by-value) without selection or allocation. It exits 0 in 20.26 wall
seconds and 198,303,744 bytes peak private memory. The clone is not
self-resolving, and all 8 reachable calls (in `pnForwardStep` and
`pnReverseStep`) report `not placed` under the facts available at those sites.
This confirms the refusal without a long run; it is not admission.

The program contract supplies everything the bound needs: `2 <= w3 <= 6`,
`2*w3 <= ell` and `W3a = W3b = (ell+w3-1)//w3`. With `k + 1 <= W3b` and `w3`
enumerated over its declared domain (the policy `Site_facts` already uses for
its candidates), `k*w3 <= ell-1` follows, and both arms of
`n = min(w3, ell-k*w3)` keep the cascade endpoint at most `pnR+ell`. What was
missing is a candidate: `Site_facts` proposed only family-relative bounds, and
`pnForwardStep` has wires of its own, so the call-only endpoint candidates of
`ebba0820` do not apply to it.

`compiler/lib/qppm_passes/site_facts.ml` now proposes, for a formal that scales
a wire rather than being its base (`pnR + k*w3`), the candidate
`p + 1 <= H`. `H` is either the globals-only upper bound of a caller loop binder
or the leading minuend of the actual (`W3a-1-x` gives `W3a`), when the actual
is a sum or difference of names and literals over that binder; or `H` is the
caller's own previous-round bound on a formal it passes on. As for every
candidate, the fact is kept only if it is proved at every reachable site under
the caller's facts and trip facts, with the existing scope check against a
caller or binder shadowing a name of `H`. A reversed range passed through
`pnReverseRound -> pnReverseHalfA -> pnReverseStep` reaches the cascade in a
fourth round, so `compute` keeps its three rounds and then continues only while
a round changes the table, at most three more. A table already stable after
three rounds is unchanged. No syntax, option, source premise or parameter value
is added.

A new block in the existing `multicode_layout` suite has the actual shape:
`step(k)` measures a wire of its own and calls a cascade with
`(if w3 < ell-k*w3 then w3 else ell-k*w3)` and `pnR+k*w3`, under the actual
contract. It has forward, reverse (`W3b-1-x`), passed-on and four-deep reversed
call chains. With the unchanged inference the program refuses with the
production text (`cannot establish a single code family for wire cBase + i`),
and the new block fails at its first range check. With the change, `k + 1 <= W3b`
is proved at every site, the cascade endpoint is proved inside its register,
and lowering places the cascade there. Controls: a site past the caller range
and a caller shadowing `W3b` infer no range and still refuse. The whole suite
passes in 3 seconds. `cell_decode`, `family_extents`, `merge_phase`,
`multicode_sys`, `synth_multicode`, `fuse_fanout_chain`, `nat_inequality`,
`reset_read_check`, `surgery_semantics` and `transfer_protocol` pass; `stream_z`
fails with its pre-existing `HEAD` message. All ten duplication categories pass.

One limitation is recorded rather than changed. A gadget placed by a placed
caller requires every other unshifted call site to be proved inside the family
by the ordinary footprint policy (no finite enumeration). A probe of a topology
where `step` is also called from a call-only chain shows such a refusal, and it
is identical under the unchanged inference. Facts can therefore expose that
pre-existing strictness elsewhere; the production result below does not meet
it.

Source SHA256: inference
`ceea39679a3c5d8cf1e4a4c4c00295382be5c2abd5352bc7d40dfa1048f046f0`, tests
`0387b89b7352d6b54a244ac29ec5263a72caeba02632f4499eedad3a35c2a201`; test
executable `ab985594c43850654daa4a8e91d3ca2fdb1428d09513db336806aeb6e8cb238f`,
production driver `940e6d4b60c0c31456135cd5bc6bdb83bc51177019f7c382e35e00f147950002`,
both from the private build directory `_build_audit_pinnacle_20261019`.
Scratch receipts: `PinnacleCascadeFootprint` and `ScalarRange_*.log`. These are
focused results, not banked QEC admission. Completion remains
**37.5% (3/8), change 0 percentage points**.

### Production result with caller ranges, and passed-on formals (19 October 2026)

`PinnacleScalarRangeBanked254` runs the handoff command unchanged (same
canonical QPPM, catalog, layout and options) on the `61c4f23c` driver
`940e6d4b60c0c31456135cd5bc6bdb83bc51177019f7c382e35e00f147950002`, unchanged
before and after; the output prefix is new and the caps stay 10,800 seconds /
4 GiB. It exits naturally with **exit 1 after 6,222.27 wall seconds**, 5,885.64
sampled CPU seconds and 2,617,020,416 bytes peak private memory; Beverland
compiles ran concurrently, so timings are diagnostic. Clone families take
1,306.11 CPU seconds, call-site inference 743.88 (three rounds; the table was
already stable) and gadget selection 2,335.73. There is no QEC, System or VM
output.

The `cxCascade__tBase_e7f9684` refusal is gone: that clone now has 7 facts at
every round after the first. The first refusal moves to its sibling:

`program -> qecEntryContract0 -> pnAllPrimes -> pnPrimeStep -> pnResidueForward
-> pnForwardStep -> cxCascade__tBase_e54dd25`: cannot establish a single code
family for `cBase + qecSpecial155`.

This is the `j` cascade (`cBase = pnD + j*w3`). `pnForwardStep` has both forward
ranges (2 facts), but `pnReverseStep` has only `k` (1 fact) and `pnReverseRound`
none. `pnReverseRound` has wires of its own and passes `j` on unchanged to
`pnReverseHalfA/B`; it uses `j` scaled only in a record index, so the candidate
filter (a formal scaled in a wire or call actual) never proposed its range
`j + 1 <= W3a`, from the actual `W3a-1-x` of `pnReverseRounds`.

The filter now also admits a formal the gadget passes on in any call actual;
proposals still need a sum-or-difference actual over a caller binder, or a
caller fact, and are proved at every site. The regression's reversed chain now
starts at a gadget with a wire of its own, as `pnReverseRound` does: it fails on
the `827e9914` inference at its first range check and passes with the change.
The layout suites pass as before (`stream_z` keeps its pre-existing failure);
all ten duplication categories pass. The production retry follows. Completion
remains **37.5% (3/8), change 0 percentage points**.

### Reverse range in production; the release operand (19 October 2026)

`PinnacleReverseRangeBanked254` runs the unchanged handoff command on the
`b55ce66d` driver `efa6f3340df16c722939c7c4cb79273a3b5232cc6b3682bbe969336528a478bb`
(unchanged after the run; receipt recorded at launch). It exits naturally with
**exit 1 after 9,865.58 wall seconds**, 8,548.72 sampled CPU seconds and
3,295,141,888 bytes peak private memory, under the 10,800-second / 4-GiB caps;
Beverland compiled concurrently. Clone families take 1,651.53 CPU seconds,
call-site inference **2,865.61** (up from 743.88: more candidates and rounds)
and gadget selection 2,549.22. No QEC, System or VM output.

Both cascade refusals are gone: no `pnAllPrimes` path refuses. The first refusal
is now `program -> qecEntryContract0 -> pnTailPhase ->
powerProductRelease__k_v4_qecParam6_e373bae_qecParam7_ed6a8f9`: no single family
for `pnB + qecSpecial7 + 2^(3 - qecSpecial6)`. This is the `k = 4`, `ppBase = pnB`
release copy; with `u < 4` and `1 <= v < 2^(3-u)` the wire is at most `pnB + 15`,
and the contract gives `pnTop = pnB + D + 1` with `2^(w1 - w1//2) <= D` and
`f + 3 <= D`, `24 <= f`. The bound holds; the prover did not find it.

The existing focused `--pinnacle-selector` mode gains a release branch: it
replays the actual preparation, extracts the one matching access (its binders
`v in [1, 2^(3-u))`, `u in [0, 4)`) and proves it under the actual hook facts.
It reproduces the failure in 9 seconds (upper bound false under both policies).
The finite check of `Nat_inequality.le` enumerates a small binder only from a
hypothesis `v <= literal`, while a loop gives the trip fact `u + 1 <= 4`. It now
also reads `v + c <= hi` as `v <= hi - c`, the exact natural consequence; the
lower bound must still be a hypothesis. With it the actual upper bound proves,
`Code_layout.resolve` places the operand in Processing, and a bank ending at
`pnB + 8` and an empty fact context both still refuse (23 seconds). A new
`nat_inequality` case of the same shape proves `+ 1 <= 16`, refuses `<= 15`, and
does not enumerate without the trip fact; it fails on the previous prover. The
`nat_inequality`, `multicode_layout` and layout suites pass (`stream_z` keeps its
pre-existing failure); all ten duplication categories pass. The wider
enumeration can add inference time; the production retry follows with a
14,400-second cap. Completion remains **37.5% (3/8), change 0 percentage points**.

### Release operand in production; the gradient-register selector (19 October 2026)

`PinnacleTripBoundBanked254` runs the unchanged handoff command on the
`ce2af038` driver `ea76cf5229021c96cfba1d2bfed5a4bb2be1ce9002fc580a864f55740f48fbf7`
(unchanged after the run; receipt recorded at launch) with 14,400-second /
6-GiB caps. It exits naturally with **exit 1 after 6,490.83 wall seconds**,
6,339.39 sampled CPU seconds and 3,319,283,712 bytes peak private memory.
Clone families take 1,315.52 CPU seconds, call-site inference 1,833.16 and
gadget selection 2,097.74. No QEC, System or VM output.

The `powerProductRelease` refusal is gone. The first refusal is now in the
entry wrapper's program body (`program -> qecEntryContract0`): the program's
index-to-wire selector `sel(t)` (`t < m`: `t`; else by `(t-m) mod 3`: `pnD`,
`pnA` or `pnB` plus `(t-m)/3`) at the gradient register `t = m + 3*i + 1`,
`i < gradBits`, which is `pnA + i`. The contract gives `gradBits <= D`,
`3*D <= m` and `pnB = pnA + D`.

A new `qecEntryContract0` branch of `--pinnacle-selector` extracts both actual
gradient-register operands and reproduces the failure in 8 seconds (lower and
upper bounds false). Every sub-goal (`n+1 <= 2m`, `3i+3 <= m`, `arm+1 <= pnTop`)
proves alone; the combination failed because the linear core had no remainder
rule and treated a product with a decided selector factor as an atom. Under the
finite-certificate policy only, `Nat_inequality` now (i) reduces `a mod d` to the
constant's Euclidean remainder when every variable coefficient of `a` is
divisible by `d`, the companion of the existing exact division rule, and (ii)
scales a product by a factor whose exact linear form is a constant. With them
both operands prove in under 0.1 CPU seconds each, `Code_layout.resolve` places
them in Processing, and a bank ending at `pnA` and an empty fact context still
refuse. New `nat_inequality` cases cover the reduction, a false bound, a
non-divisible remainder and the unchanged ordinary policy, and an exhaustive
sweep checks every accepted remainder/product fact at all assignments; they fail
on the `ce2af038` prover and pass now. The `pnLoop1` and release selectors, the
layout suites (`stream_z` keeps its pre-existing failure) and all ten duplication
categories pass. Completion remains **37.5% (3/8), change 0 percentage points**.

### All program-body operands resolve (19 October 2026)

Rather than wait for one production refusal per run, a temporary probe applied
the production per-wire resolution (`Code_layout.resolve` under the entry
wrapper's actual contract facts) to all 56 program-body accesses of the prepared
source. After `cbe4f3fe`, 52 resolve and 4 fail, all in the selector's own-index
arm: `t = mx + my - 1` and `t = mx + my - 1 - v`, `v in [1, my)`, which is below
`m` (contract `mx + my = m`, `1 <= my`), so the quotient is 0 and the wire is `t`,
in Memory. Each sub-goal proves alone; the bracket's impossible positive arm
was not ruled out because that check used only the linear core, which does not
case the monus `my - 1`. In finite mode the check now retries once with the
full search (monus cased, no enumeration, so it does not re-enter itself). All
56 accesses then resolve, at unchanged sweep cost (74.3 against 76.4 CPU
seconds).

The `qecEntryContract0` branch of `--pinnacle-selector` now also requires every
program-body operand to resolve. A `nat_inequality` case of the own-index shape
proves the bound and, without `1 <= my`, refuses it; it fails on the `cbe4f3fe`
prover. The `pnLoop1` and release selectors, the layout suites (`stream_z` keeps
its pre-existing failure) and all ten duplication categories pass. The
production retry from `cbe4f3fe`, which lacked this change, was stopped by the
assistant after 20 minutes so the retry could start from this commit; it is not
a compiler result. Completion remains **37.5% (3/8), change 0 percentage points**.

### First banked QEC (20 October 2026)

`PinnacleAssembleProfile` runs the unchanged handoff command (GB254 banks,
distance 16, `--specialize w1=7`, `--requires --entry-contract`, synth-rotations,
clone-by-value, merge-windows) on driver `bf5e4b7b...` built from `3708ad61`
with the uncommitted profile stages of `d127e8cc`. It **exits 0** after
24,345 wall seconds and 23,706 sampled CPU seconds, peak private memory
8,397,385,728 bytes, and writes a **54,312,225-byte banked QEC** (SHA256
`34bc4816bd0735827a7401d1e07f1ba4b82cce7079d7fcf11d8543f9df1ba4ea`, 63 gadgets;
eight unreachable gadgets dropped) after the driver's parser readback. It stays
in scratch, not installed.

The profile names the earlier silent phase: family admission in assembly,
`qec assemble: admit families`, takes **17,415.58 CPU seconds** of the run (clone
families 1,364, call-site facts 1,961, final placement 605, refusal settling
375). It retries the same block-index proofs for every operand of the emitted
file; 892 layout obligations it cannot prove are carried as `requires` of
`qecEntryContract0` and the gadgets, not admitted. A per-unit memo of those
proofs is being measured (`PinnacleAdmitMemo`).

This is the first multi-family Pinnacle QEC; it is not milestone-4 completion
(frame elimination, two-slot production matching, shared engine, maintained
memory) and its carried obligations belong to milestone 5. Completion remains
**37.5% (3/8), change 0 percentage points**.

### Production retry with every program-body operand: silent after allocation (19 October 2026)

`PinnacleOwnArmBanked254` runs the unchanged handoff command on the `10aa153a`
driver `bc11d883ca1e919d2df9d9033d3fb65ff1325f481e88c303b513db024823c678`
(unchanged after the run; launch tree clean) with 14,400-second / 6-GiB caps.
It reaches the **wall cap** (14,400.80 seconds, 13,866.42 sampled CPU seconds,
5,420,318,720 bytes peak private memory). This is a cap event, not a compiler
refusal; there is no QEC, System or VM output.

No operand refusal is reported any more. Clone families take 1,202.95 CPU
seconds, call-site facts 2,239.13, final placement 783.30 and gadget selection
2,440.91; the retention retry reuses the selection, and resolution plus
allocation of every gadget completes in 13.66 CPU seconds. Seven gadgets never
allocate in that fixpoint (`cxCascade`, `mxDescending`, `mzDescending`,
`pnPhase`, `pnVentApply`, `powerProduct`, `powerProductRelease`; 7 to 9 attempts
each); their clone-by-value copies do. The remaining ~7,200 CPU seconds pass
with no profile line: the refusal diagnosis, the settling of refusal reasons
(up to one round per gadget), the program body's lowering and assembly were not
profiled stages. `53c4092a` makes each of them a stage and names every settle
round, so a short retry can show which one takes the time. Completion remains
**37.5% (3/8), change 0 percentage points**.

### Historical production run after exact floor constants (19 October 2026)

The whole-source banked compiler launched from **`69ad040a`**, using the
floor-constant fix in `be0f7845`, completes all three inference rounds. Each
evaluates 15 generic Jones candidates, refuses the six Memory upper candidates
and retains nine Processing facts: the three lower bounds, three non-strict
upper bounds and three strict upper bounds. Thus **all 6/6 required Processing
bounds now propagate**, including the reverse target previously unresolved.
No additional source assumption or language syntax was introduced.

Initial clone assignment and demand take 575.125 and 421.140 CPU seconds.
Synthesis assignment reuses the existing result in 0.000 CPU seconds with 36
allocated words. Generic Jones inference takes 103.84 / 105.14 / 104.20 CPU
seconds; complete call-site inference takes 527.406 CPU seconds. Final
whole-program layout placement **passes** in 575.015 CPU seconds. The compiler
then completes 36 gadget selections and reaches `pnForwardStep` selection.

The supervisor stops the run at the predeclared 3,600-second wall limit:
**3,602.1542206 seconds** elapsed, 3,564.109375 sampled CPU seconds, peak private
memory 1,189,953,536 bytes and peak working set 1,186,643,968 bytes. The 4-GiB
memory ceiling is not reached. No QEC output exists, so parser readback,
System compilation and VM admission cannot follow. This is a bounded incomplete
run, not a compiler refusal or a successful banked artifact. The completed
layout and six propagated bounds are narrower evidence.

The trace also selects unreachable imported declarations such as `gQftMeasure`
and `gidneyCompare`. The subsequent compiler change above reuses existing call reachability
under an explicit `--closed-program` CLI option; default library compilation
keeps all exports. This introduces no program-language syntax and does not
remove any reachable call or downstream admission check.

The source/catalog/layout fingerprints remain unchanged. The executable SHA256
is `a34d5bb20eb5258eff2f6c07df64adf2c56aa0b5d3be4e47cf4afaf7af142912`.
`PinnacleFloorConstantBanked254.run.json` retains launch identity and measurements.
Concurrent literature documentation and manuscript preview compilation do not
change the frozen compiler; timings are diagnostic. Completion remains
**37.5% (3/8), change 0 percentage points**.

### Exact floor constants in the actual reverse bounds (19 October 2026)

The finite-only linear division rule now divides every nonconstant coefficient
exactly and floors the constant with `Z.fdiv`. This retains the existing
integer-coefficient machinery and opaque monus fallback, while making
`(3*i+2)/3=i` available inside hypotheses as well as goals. A positive divisor
and divisibility of every variable coefficient remain required. Ordinary
search, source requirements and syntax are unchanged.

The existing Nat harness passes in **11.3962151 seconds**, including negative
constants, negative coefficients, nondivisible coefficients, zero divisors
and undecided-underflow refusals. The prepared-source reverse diagnostic
requires exactly three actual Jones targets and all three strict upper bounds.
It passes in **10.3177512 seconds** under each original 78-fact context; the
three required bounds take 0.188 / 0.187 / 0.188 CPU seconds. Both selected
quotient branches, the existing quotient range and the lower-bound assertions
also pass. Peak working memory is 203,870,208 bytes; limits are 120 seconds and
4 GiB. Build and duplication guard pass in 21.7052323 and 23.1 seconds.

Receipts are `PinnacleFloorConstant{Nat,Reverse}.run.json`. Nat source SHA256 is
`a786db35d59e5d4b9ab5946e6878478d5e4e00020230d4f9ee062fe4280a86ba`;
actual-source diagnostic executable SHA256 is
`8c540766fe5c64b22f995f196fd95ba53e73c92a6e102947ba917ae4d6697a98`.
The unchanged source is 3,799,911 bytes; these working-tree results are based
on `2428005b`. The concurrent guard is disclosed in the focused receipts.

The preceding `PinnacleGoalMonusReverse` search-order attempt failed, and its
production-library change was removed. `PinnacleReverseArms` isolated the
quotient-one branch before this correction. Those exit-2 receipts remain
historical failures. The production retry above now propagates the successful
floor-constant change through all three complete inference rounds, retaining
**6/6 required bounds**. The earlier 5/6 receipt below is preserved separately;
no complete paper System/VM result is established.
Completion remains **37.5% (3/8), change 0 percentage points**.

### Previous production frontier after interval reuse (19 October 2026)

The banked compiler, launched from **`fdfd5452`** with interval reuse in
`e5d90c53`, completes three inference rounds. Each retains seven generic Jones
facts: the three lower bounds, non-strict `jA`/`jB` uppers and strict `jA`/`jB`
uppers. Thus **5/6 required Processing bounds** propagate, up from 4/6.
Each round evaluates 15 candidates with eight distinct failures.

Only `jTarget+1<=pnTop` remains unresolved. Its first failing call is
`pnReverseStep`, with `i` in `[0,ell)`, `n=(3*i+2)/3`, `d=D-ell-1`, and target
`(1-n/d)*(pnA+ell+1+n)+(n/d)*(pnB+ell+1+(n-d))`. The original source constraints
suffice for this bound; no stronger source precondition is proposed. The subsequent focused correction above proves all three actual reverse-step
targets; the subsequent production retry above propagates all six required bounds.

After all three complete rounds and entry into final placement, the assistant
stops only the owned compiler. No banked QEC is emitted; this is not a compiler
refusal, user stop or resource-cap event. Limits remain 3,600 seconds and 4 GiB.

| Measurement | Result |
|---|---:|
| Wall time / CPU at stop | 1,538.0077206 / 1,519.578125 seconds |
| Peak private / working memory | 931,463,168 / 934,318,080 bytes |
| Initial clone assignment / demand | 574.187 / 409.094 CPU seconds |
| Reused synthesis assignment | 0.000 CPU seconds, 36 allocated words |
| Three generic Jones inference rounds | 86.78 / 89.06 / 88.81 CPU seconds |
| Complete call-site inference | 482.312 CPU seconds |

The source/catalog/layout are unchanged. Production executable SHA256 is
`aae3b8e4568f53ce24dc469ee28290a7548257b7267ebc27c5f744e0064a03fd`.
`PinnacleIntervalBanked254.{run,stop}.json` retains the command, launch hashes,
complete candidate accounting and failing actual operand. Later documentation
commits and unbuilt search-order edits do not change that launch identity.
The concurrent repository guard is disclosed; timings are diagnostic.
No complete paper System/VM result is established.
Completion remains **37.5% (3/8), change 0 percentage points**.

### Reused interval bounds on actual accumulator calls (19 October 2026)

`Code_layout.prove_le` now supplies unconditional bounds from its existing
`interval []` function to the opted-in finite call-site search. It collects
maximal bounded subexpressions and preserves the original selector expression,
so shared branch conditions remain correlated. The interval function is moved
within its existing file, not duplicated. Ordinary queries are unchanged; zero
or symbolic modulus and overflowing intervals cannot introduce a bound.

The existing arithmetic harness passes in **11.0309732 seconds**, including
false tighter bounds, zero/symbolic modulus and overflow controls. The actual
prepared `pnAccumulate` source contains four Jones calls in two mask-loop
scopes, hence **eight** `jA`/`jTarget` upper operands. All eight required strict
upper assertions now pass in **24.0096631 seconds**, under the original 78
source/trip facts plus mechanically derived unconditional interval bounds.
Each enhanced proof takes 0.594–0.781 CPU seconds; ordinary comparisons remain
unresolved. Peak working memory is 204,361,728 bytes, below the 180-second/4-GiB
limits. The initial diagnostic expected only two operands and stopped before
any bound check; its count was corrected to require all eight actual operands.

The unchanged installed source SHA256 is
`ae2a8cace3dafcbd8ee5ac50830cb2406b49a14686ad2f38b50ced36dd935a55`.
Code-layout source SHA256 is
`f692876890c2c5fdbc3b2e23a197bfa3b8f8095a7901161e8296dc96b950f1fd`;
the final actual-source test executable is
`3cccb20eae93fb8732d456ec5f2932780cf38858d5ae8cea0a3658b5b99a2f2b`.
These working-tree results are based on `a388509e`; receipts are
`PinnacleIntervalNat.run.json` and `PinnacleIntervalAllOperands.run.json`, with
initial extraction-only failures retained under `PinnacleIntervalSource` and
`PinnacleIntervalScope`. No source assumption, new syntax, authored artifact or
Nat rule is added. The subsequent whole-source run above confirms **5/6 required bounds**;
focused results alone do not establish complete bank admission.
Completion remains **37.5% (3/8), change 0 percentage points**.

### Earlier production frontier after exact-source corrections (18 October 2026)

The banked compiler launched from **`ce275f04`**, with arithmetic changes in
`2d7799ea`, completes all three inference rounds. Each retains five generic
Jones facts: `m<=jA`, `m<=jB`, `m<=jTarget`, `jB<=pnTop`, and `jB+1<=pnTop`.
The non-strict upper bound is redundant: **4/6 required bounds** now propagate,
up from 3/6. Each round evaluates 15 candidates and records 10 distinct failures.

The remaining `jA+1<=pnTop` and `jTarget+1<=pnTop` failures now occur in
`pnAccumulate`, for a mask in `[1,2^w4)`. Its actual three-arm lookup uses
indices `w4+popcount16(mask)-3` and `w4+popcount16(mask)-2`. This is distinct
from the earlier residue `jB` and mapped phase witnesses, which no longer
supply the first failures. Each remainder bit is bounded by the existing
interval engine; connecting that result to call-site inference is the next step.

After complete inference and entry into final placement, the assistant stops
only the owned compiler to address these known missing bounds. This is an
intentional stop, not a compiler refusal, user stop or resource-cap event.
The unchanged limits are 3,600 seconds and 4 GiB; no banked QEC is emitted.

| Measurement | Result |
|---|---:|
| Wall time | 1,455.7775068 seconds |
| CPU at stop | 1,436.515625 seconds |
| Peak private / working memory | 731,828,224 / 735,432,704 bytes |
| Initial clone assignment / demand | 578.891 / 418.859 CPU seconds |
| Reused synthesis assignment | 0.000 CPU seconds, 36 allocated words |
| Three generic Jones inference rounds | 53.55 / 55.53 / 53.73 CPU seconds |
| Complete call-site inference | 378.625 CPU seconds |

The unchanged input is 3,799,911 bytes. The production binary SHA256 is
`2ce3db0c52ba41ef23fa789a327a7730b255d52e17048731b3fe6ba8fb2dd8f5`.
`PinnacleExactHalfBanked254.{run,stop}.json` records the command, source/catalog/
layout hashes, candidate accounting and terminal placement stage. Concurrent
analysis builds/tests and repository guards are disclosed in that receipt;
these timings are diagnostic, not a controlled performance comparison.
Later catalog/documentation commits do not change the launch revision.
No System schedule or VM result is established.
Completion remains **37.5% (3/8), change 0 percentage points**.

### Independent two-slot seed catalog (18 October 2026)

The existing analysis implementation now constructs a two-slot GB254 catalog
from exact positive seed rows and the published matching topology. The actual
`cxCascade` ZZ/XZ measurement shapes are extracted through the shared reader;
test seed labels remain explicit component inputs, not a grounding of the
source's symbolic operands. Existing part/system algebra, parser roundtrip and
corrupted bridge/frame controls pass in **3.4102703 seconds**, with 92,176,384
bytes peak working memory. The 180-second/2-GiB limits are not reached.

Each tested graph has 16 matching bridges, 72 edge ancillas and 41 global cycle
checks, for 581 parent/vertex/cycle extraction rows. The existing graph selector
still rejects this unsupported two-slot cycle protocol. System readout masks
overlap part correction masks; production recovery must replace those legacy
correction paths and apply recovery once. No physical placement, adjacency,
two-slot System execution or VM result is inferred. The ordinary exported
catalog remains unchanged. See the [integration plan](../System/README.md#two-slot-catalog-and-pending-graph-integration).

The separate analysis build/test ran while `PinnacleExactHalfBanked254` was in
progress; its production executable hash stayed unchanged. These timings are
diagnostic, not a controlled performance comparison. Receipts and source hashes
are under `PinnacleSeedPair`, with commands in `DirectCompiler.log`.
Completion remains **37.5% (3/8), change 0 percentage points**.

### Focused exact-division correction (18 October 2026)

The existing `finite=true` arithmetic path now divides a linear form by a
positive literal only when its constant and every coefficient divide exactly.
This establishes the source's `(2*w3)/2 = w3` relation without flattening an
undecided monus. Ordinary search, program syntax and source assumptions are
unchanged. The same installed 3,799,911-byte QPPM supplies all operands and facts.

| Check | Result | Wall seconds |
|---|---|---:|
| Existing Nat harness | Pass, including coefficient, monus and refusal controls | 10.8505729 |
| Three actual `pnAccumulate` Jones `jB` operands, each under 78 facts | All three `m<=jB` bounds pass with `finite=true` | 5.6726161 |
| Actual `pnReverseStep` residue target | Required full-context quotient and target assertions pass | 8.7266598 |
| Mapped `pnPhase` upper-half call, each operand under 83 facts | Required exact count of two operands and both `jA+1<=pnTop` / `jTarget+1<=pnTop` assertions pass | 15.9946269 |

All processes exit naturally with code 0 under the same 120-second/4-GiB
limits. The phase assertions follow an initial successful 15.9543379-second
inspection; its assertion-only rebuild takes 7.6135413 seconds. In the final
required run, the two enhanced bounds take 0.282 and 0.218 CPU seconds;
ordinary-mode comparisons remain false. The duplication guard passes in
25.1 seconds.

Raw receipts are `PinnacleExactHalf{Nat,Accumulate,Reverse,Phase,Required}.run.json`
in the existing audit scratch directory, with matching stdout/stderr and build
logs. Nat source SHA256 is
`0d0397061840df942e6c7df681167ad981025b84c84f11f09277b5fa1995c718`;
the final required-phase executable is
`709727520741967fa3d6c6753bc0008421f1d996195e080eae9a7fcaee47c92e`.
These are working-tree results based on `6070b857`, separate from its frozen
production binary below.

The previously failing extracted witnesses now pass locally. This does not
establish propagation over all generic Jones calls or a banked QEC, System or
VM result. The subsequent complete inference reported above retains **4/6
required bounds**, with the remaining failures at another accumulator lookup. Completion remains **37.5% (3/8), change 0 percentage points**.

### Earlier focused infeasible-branch correction (18 October 2026)

The existing `finite=true` search now skips a conditional's then-arm only when
its checker proves the complementary strict bound under the current facts.
Ordinary search remains unchanged; no source assumption is added. This follows
the earlier production run below. The subsequent exact-division correction and
whole-source inference above establish the later frontier.

The prepared-source diagnostic reads the installed QPPM and reuses rotation
synthesis, residue splitting, admission normalization and the original contract
hook. The `PinnacleImpossibleArm` receipts record these focused results:

| Check | Result | Wall seconds |
|---|---|---:|
| Existing Nat harness | Pass, including certificate and branch/refusal controls | 10.8365597 |
| Three actual `pnAccumulate` Jones `jB` operands, each under 78 facts | `m<=jB` true with `finite=true` for all three; ordinary mode remains false | 6.3218221 |
| Mapped `pnPhase` upper-half `w3` call, under 83 facts | Both `jA+1<=pnTop` and `jTarget+1<=pnTop` remain false in both modes | 7.8711338 |
| Actual `pnReverseStep` residue target | Existing full-context quotient and target assertions still pass | 8.5228510 |

All four processes exit naturally with code 0. For the accumulation and phase
inspection modes, this records completion of the comparison: the printed
Boolean results, not exit 0, describe the bounds. The phase failures at this
checkpoint are closed locally by the exact-division result above. These checks do not establish propagation to
every generic Jones call, a new retained-fact count, or a whole-bank result.
The production result at this historical checkpoint was **3/6 required bounds**.

These receipts describe working-tree changes based on `6070b857`, with Nat
source SHA256
`91bf60f3c324a84543fc53cb88ca49a5b3454b13a001ce752c21579b73003d25`
and source-diagnostic executable SHA256
`8db7451eb6bbdb27fc001902297af40947ec31c93072ae01b3f099eda7839fc7`.
The installed input remains the same 3,799,911-byte stage. Commands, fingerprints
and raw logs are recorded in `DirectCompiler.log` and scratch receipts
`PinnacleImpossibleArm{Nat,Accumulate,Phase,Reverse}.run.json`.
Completion remains **37.5% (3/8), change 0 percentage points**.

### Earlier production frontier after certificate reuse (18 October 2026)

The actual banked `prepare_qec` retry on committed **`6070b857`** completes
all three call-site inference rounds. Each retains four generic Jones facts:
`m<=jA`, `m<=jTarget`, `jB<=pnTop`, and `jB+1<=pnTop`. The non-strict `jB`
upper bound is redundant for the six required Processing bounds, so coverage
improves from **1/6 to 3/6**, not 4/6. The retained list follows from all 15
candidates, the 11 distinct failed candidates and the four-fact count in each
round.

| Required bound still missing | First failing source context |
|---|---|
| `m<=jB` | `pnAccumulate`, residue index in `[0,f)` |
| `jA+1<=pnTop` | Mapped `pnPhase`, upper-half product for width `2*w3` |
| `jTarget+1<=pnTop` | The same mapped `pnPhase` call |

After complete inference and entry into final placement, the assistant stops
the owned compiler to investigate these known failures. Elapsed time is
**1,420.3145403 seconds**, CPU at stop **1,404.671875 seconds**, peak private
memory **698,531,840 bytes**, and peak working memory **693,813,248 bytes**.
Clone assignment takes 568.265 CPU seconds, demand 412.672, and complete
call-site inference 344.031. Final synthesis assignment is reused (0.000 CPU
seconds, 36 allocated words).

This is an intentional incomplete run, **not a compiler refusal, user stop or
resource-cap event**. The original limits remain 3,600 seconds and 4 GiB. It
emits no QEC artifact and establishes no System/VM result. The stop occurs in
final footprint classification of `pnReverseHalfB`.

The unchanged source/catalog/layout fingerprints and full phase/candidate
evidence are retained under `PinnacleCertifiedBanked254`. Its executable SHA256
is `34ea80b8aa3455e2d5d39a1420aeb5ef110ca8696c6cf51700d5a631a38e61bb`.
The launch revision and source hashes describe the frozen production binary;
subsequent source edits for the remaining failures were not part of this run.
Completion remains **37.5% (3/8), change 0 percentage points**.

### Earlier production banked compilation (18 October 2026)

The actual `prepare_qec` run on committed **`ecf5f7d0`** reaches the fixed
one-hour limit during `pnForwardStep` selection. It emits **no QEC artifact**
and reports **no terminal compiler refusal**. The supervisor's successful exit
only records that it enforced the limit; the compiler child exits -1. This is
a bounded incomplete run, not banked admission or a System/VM result.

| Measurement | Production result |
|---|---|
| Elapsed time | 3,601.0010519 seconds |
| Last sampled compiler CPU | 3,563.015625 seconds |
| Peak working memory / private memory | 842,407,936 / 838,209,536 bytes |
| First clone assignment / demand | 553.015 / 403.485 CPU seconds |
| Final assignment reuse | Observed: 0.000 CPU seconds, 36 allocated words |
| Site-fact rounds | All three complete; one generic Jones fact retained in each |
| Last completed paper selections | `pnPhase`, `pnLoop1`, `pnTailPhase` |
| Last active stage | `qec select pnForwardStep` |

The retained generic fact is **`m <= jA`**. This identification uses the actual
singleton Jones accesses, the 15 candidates constructed by `Site_facts`, all
14 failed-candidate records in each round, and the one-fact count; it is not
inferred from the count alone. The other five required Processing bounds
remain unproved in this run. In particular, `m <= jB` fails at `pnAccumulate`
and `m <= jTarget` at `pnReverseStep`. The earlier completed diagnostic retained
`m <= jB` instead; the focused improvements have not preserved every earlier
whole-source success.

| Required bound still missing | First failing source context |
|---|---|
| `m <= jB` | `pnAccumulate`, residue index in `[0,f)` |
| `m <= jTarget` | `pnReverseStep`, residue index in `[0,ell)` |
| `jA+1 <= pnTop` | Mapped `pnPhase`, upper-half product for width `2*w3` |
| `jB+1 <= pnTop` | `pnReverseStep`, trailing-bit lookup for width `2*w3` |
| `jTarget+1 <= pnTop` | Mapped `pnPhase`, upper-half product for width `2*w3` |

The existing source selector diagnostic extracts `pnReverseStep` after the
same rotation synthesis, residue splitting and admission normalization. Its
three Jones targets are identical up to binder names; the third exactly matches
the production failure. The full contract supplies 76 facts, or 78 with loop
bounds. The lower bound remains unproved with either ordinary or opted-in finite
search (1.141 and 1.468 CPU seconds respectively). The diagnostic completes in
7.4453032 wall seconds; exit 0 records inspection, not admission.

The focused test's premises all occur in the source. Thus changing search mode
alone does not resolve the difference between the selected geometry context and
the full contract. This baseline comparison adds no premise. Receipts use prefix
`PinnaclePreparedResidueContext`; the preceding unprepared comparison is retained
separately because its extra mapping selector did not match production.

The unchanged input is 3,799,911 bytes, SHA256
`ae2a8cace3dafcbd8ee5ac50830cb2406b49a14686ad2f38b50ced36dd935a55`.
The production executable SHA256 is
`11b3332863603ee211b159c2b68f5dc70a192c899f393c10e29e5f524a4e62f7`.
The exact command, catalog/layout fingerprints, phase trace and fixed
3,600-second / 4-GiB limits are retained under scratch prefix
`PinnacleAssignmentReuseBanked254`; `DirectCompiler.log` records the command.
The observed reuse removes the identified redundant assignment, but this
unfinished run does not establish a whole-source speedup.

Completion remains **37.5% (3/8), change 0 percentage points**. Paper protocols
and architecture remain the next open milestone; no generated stage is installed
from this run.

### Reusing the existing arithmetic certificate checker (18 October 2026)

The source-based comparison isolates the missing step: for the actual quotient
numerator `n=(3*i+2)/3` and denominator `d=D-ell-1`, the full context proves
`1<=d` but loses `n+1<=2*d`. The same target and quotient bound pass with the
focused geometry subset. All 18 selected contract facts are checked as exact
members of the 76 source facts; the two loop facts give contexts of 20 and 78
facts respectively. This diagnoses proof-search sensitivity, not a missing
source premise. The pre-fix receipt is `PinnacleResidueSubgoals`.

`Nat_inequality` now reuses `Sysc_lin.simplex_alone` and its existing exact
certificate recheck on already-linearized forms. The adapter uses local
structural atom identities and checked integer conversion, rejecting out-of-range
coefficients and `min_int`. It adds no arithmetic evaluator, global fact cache,
source premise or language syntax. The existing call-site `finite=true` opt-in
enables the certificate route, including its quotient and monus side queries;
ordinary footprint queries retain their previous path. Up to two pivot-limited
simplex attempts can precede the existing walk in each opted-in core query, so
this adds bounded work rather than preserving the original total work budget.

The actual prepared source now proves **`n+1<=2*d` in 0.031 CPU seconds** and
**`m<=jTarget` in 0.063 CPU seconds**, with all 78 facts. Both are assertions in
the existing selector test. The run completes in **9.1306311 wall seconds**;
ordinary mode remains unresolved. The Nat regression suite also passes in
**10.5954826 seconds**, covering atom/context isolation, integer-range refusal,
opaque monus, the expanded residue context and prior arithmetic controls.
Receipts use `PinnacleCertifiedContext` and `PinnacleCertifiedContextNat`;
the exact source diagnostic binary SHA256 is
`16c40a03e301728e99ab91fe4c8be16752dde128319699099652e2d007901527`.

This closes the identified source witness. It does not establish that every
reachable Jones call is placed or that the whole banked QEC is admitted; those
require the production retry. Completion remains **37.5% (3/8), change 0
percentage points**. No generated Audit stage changes in this fix.

The other recorded failure witnesses also have sufficient authored premises.
For `pnAccumulate`, `0<=i<f` reduces `(3*i+1)/3` to `i` and its quotient by
`f` to zero, leaving `jB=pnAcc+i=m+i`. For the two mapped upper-half product
witnesses, the loop bounds give `address+1<=pnA+2^(w3+1)<=pnB<pnTop`.
For the trailing-bit witness, the mask range gives `ctz(mask)<2*w3`, hence
`jB+1<=pnB+ell+2*w3+1<=pnTop` using `ell+4*w3<=D`. These algebraic checks
explain why the compiler should be able to discharge those particular failures;
they are not formal verification or evidence for all reachable calls.

### Bank-bound diagnosis on the corrected source (18 October 2026)

**Historical diagnosis:** the focused checks and the successive cloning retries
below preceded the production run above. They did not themselves establish
whole-source propagation, banked QEC or a whole-paper System/VM result.

The ordinary three-round `multicode_layout --pinnacle-sites` diagnostic completes
naturally in **444.3793849 seconds**, using the installed 3,799,911-byte QPPM.
It still retains only **one of six** shared `jonesFourT` Processing-bank facts:
`m <= jB`. This is an inspection result, not banked QEC admission.

| Missing fact | First reported caller |
|---|---|
| `m <= jA` | `pnLoop1`, lookup selector |
| `m <= jTarget` | `pnReverseStep`, residue selector |
| `jA+1 <= pnTop` | Mapped `pnPhase`, upper-half power-product loop |
| `jB+1 <= pnTop` | `pnAccumulate`, lookup selector |
| `jTarget+1 <= pnTop` | Mapped `pnPhase`, upper-half power-product loop |

Correcting product placement changes the former direct `powerProduct` witness
to the mapped `pnPhase` witness; it does not itself close these arithmetic
bounds. At this checkpoint the complete banked compile was held while those
failures were investigated. The direct compiler log records command and fingerprints;
raw receipts use `PinnacleMappedProductSites254` in the audit scratch directory.
A subsequent narrow `Nat_inequality` fix lets the existing quotient-selector
rule use current hypotheses to prove a positive divisor; its hypothesis-free
fast path remains unchanged. The actual nested `pnRes` target, including
`(3*i+2)/3`, now resolves to Processing through `Code_layout.resolve` under the
original source geometry and loop bounds. The exact call-site path,
`by_trip_facts` followed by `prove_le`, also proves both lower and upper bounds.
Both tail boundaries, missing/zero positive-divisor refusals and the existing
inequality controls pass in 12.6322852 seconds. This focused result has not yet
been propagated through a
new complete bank diagnostic and does not establish all six Jones facts.
A subsequent bounded power comparison in the same index engine closes the
actual upper-half product `jA` and `jTarget` bounds. It subtracts only proved
nonnegative differences between powers of two; exponent comparisons use the
unchanged hypothesis context with this new rule disabled. A doubled power
requires `a+1 <= b`, so exponent zero and monus boundaries are not cancelled
without evidence. At most eight distinct exponent queries run per context.
Each uses the existing search limit, so total bounded work can increase.

The preceding full suite passes in **11.0335701 seconds**, including the actual
mapped product bounds, direct residue bounds and missing/reversed/zero-bound
controls. The temporary lookup probe in that run leaves two concrete forms
unproved: the `pnLoop1` rank-selected lower bound and the `pnAccumulate`
trailing-bit selected upper bound. Both use existing source geometry; no
missing paper input explains these failures. The observational probe was then
removed, retaining all successful assertions; no further solver change or
whole-bank rerun was made. No speculative call-site fallback was installed.
The next change closes both of those exact lookup forms in the existing
`Nat_inequality` engine. It preserves outer selector order, but handles a
proved non-underflowing subtraction before descending into its operands.
After ordinary proof refusal, a small scalar interval may be checked
exhaustively: explicit literal lower/upper bounds must be proved from the
current hypotheses, at most eight values are allowed, and every value must
pass with the existing scope-aware substitution. Only one variable is split;
the remaining case budget and depth limit are shared, not reset. Unsupported
substitution returns false. This is a general bounded fallback, not a
rank/trailing-bit axiom or a concrete choice of the paper's parameters.

The actual `pnLoop1` rank-selected lower bound and `pnAccumulate` trailing-bit
upper bound now pass through `by_trip_facts`/`prove_le`. The latter checks all
five values allowed by the existing `2 <= w4 <= 6` requirement. The initial
focused suite passes in **14.2054091 seconds**, including prior residue/product
bounds, missing/wide-bound and false-member controls, 7,315 independently
evaluated unconditional accepted facts and 39,211 conditional accepted facts.
At this initial checkpoint, source programs and `Site_facts` are unchanged. Receipts are
`PinnacleLookupCurrentBuild.log` and `PinnacleLookupCurrentTests.log` in the
existing audit scratch directory. These focused results do not themselves
establish all six generic Jones facts or banked QEC admission.

The first whole-source retry with this rule, `PinnacleLookupSites254`, exposes
a performance regression during footprint classification: `pnForwardStep`
takes 94.968 CPU seconds, versus 1.281 at the preceding checkpoint. It is
deliberately stopped after **443.8565983 wall seconds**, 438.25 CPU seconds and
333,422,592 bytes peak working memory, before site-fact inference. Its binary
SHA256 is `cab962bd9198acfcb441e98b400d760b3b83705f0d4ce78385c3a6cd81c12f16`.
The monitor records interruption, not a six-fact result or admission failure.
This identifies unnecessary early proof searches as a performance concern;
the focused bound successes alone do not make that implementation ready.

The first scoped implementation restricts early monus promotion to subtractions
containing selector syntax, with existing `FoldMemo` caches scoped to the
query or immutable hypothesis state. The original final monus search remains.
The remaining slowdown is isolated to exhaustive scalar enumeration: the
actual `pnResidueForward` call to `pnForwardStep` repeatedly tries `w3=2..6`
without proving placement. Removing redundant bound searches does not resolve
that cost (58.719 CPU seconds for the call).

Finite enumeration is therefore an explicit internal option, disabled by
default in `Nat_inequality.le` and forwarded by `Code_layout.prove_le`.
Only the six individual candidate-bound forms in `Site_facts` enable it.
Ordinary footprint and PBC calls do not enumerate parameters; they retain the
selector-order improvement. Both selected interval bounds are exact members
of the current hypotheses, so their membership supplies the premises directly.
Every value must still pass; no missing bound, source assumption or parameter
value is invented. This changes no language syntax.

That focused suite passes in **11.1825662 seconds**, including the exact
rank/trailing-bit operands, residue/product bounds, finite-domain controls,
7,315 unconditional accepted facts at 36 assignments and 39,193 conditional
accepted facts. The actual one-unit footprint inspection now finishes in
**9.0540039 wall seconds**: 2.437 CPU seconds for self-resolution and **1.922
CPU seconds** for the same call, which still reports `not placed`.
This is a focused pre-clone diagnostic, not an end-to-end speed measurement
or bank admission. Its existing harness mode reuses source preparation,
requirements and `Data_footprint` APIs. Logs use the `PinnacleLookupScopedBuild`,
`PinnacleLookupScopedTests` and `PinnacleLookupScopedFootprint` scratch prefixes.
Temporary trace/feature-disable switches have been removed.

The complete-source retry with this committed implementation (`fcbb931e`),
`PinnacleLookupScopedSites254`, still shows materially slower footprint
classification overall, despite fixing the focused helper. It is stopped
before site-fact inference after **611.7622772 wall seconds**, with last
supervisor samples of 604.234375 CPU seconds and 345,026,560 bytes peak memory.
The separate pre-stop sample is 604.890625 CPU seconds. Binary SHA256 is
`dcfc516abc4f100100395c1556da9a381054e4bda1d3a3b176c13c4635cdf765`.
The receipt preserves launch provenance and records `fcbb931e` compatibility
after checking the three changed production-source hashes. There is still no
new six-fact result or banked admission from this interrupted run.

The final policy also places early monus promotion behind the same explicit
`finite` option. Ordinary footprint/PBC search therefore retains the original
ordering, while the six `Site_facts` candidate forms get both refinements.
No additional option or language syntax is added. The final focused suite
passes in **11.7557814 seconds**, retaining both exact lookup bounds and all
previous arithmetic/refusal controls. The build passes in 50.4333767 seconds;
receipts are `PinnacleLookupOptInBuild.log` and `PinnacleLookupOptInTests.log`.

The final whole-source attempt with that policy, `PinnacleLookupOptInSites254`,
reaches its fixed wall limit after **1,201.0834944 seconds**. The last sampled
CPU time is 1,185.984375 seconds and peak sampled working memory is
478,302,208 bytes; the terminated process returns -1. The first clone
assignment completes in **597.828 CPU seconds**, followed by **507.000 CPU
seconds** in clone-demand collection. Subsequent classification stops at
`pnReverseRound`, before `Site_facts.compute`; no final Jones-bound snapshot
is produced. Binary SHA256 is
`2cf024f096b6d2a093948e55f41945d560a73937b1e8ed1d31a475f65fc07e55`.
The receipt preserves the original launch commit and records compatibility
with **`35ce7ec8`** after exact source-hash comparisons. The source/catalog/layout
are unchanged. This run does not establish an end-to-end speed improvement.

Historical matching profiler labels locate the regression more precisely.
The completed `bb02c604` baseline has the same input/catalog/layout hashes and
command; its first assignment/demand phases take 118.172/136.344 CPU seconds,
compared with 597.828/507.000 at the later `35ce7ec8` checkpoint. First-pass
`jonesFourT` classification rises from 38.125 to 129.594 CPU seconds, while
`pnVentApply__pp_ee2db91_w_e3c3fad` rises from 1.578 to 35.578. Allocation also
increases. This identifies concrete profiling targets, not which arithmetic
rule causes the cost, and is not a measurement of the subsequent change.

The next narrow change reuses the existing cloning pass: it omits demand
queries for callees already classified `Placed` or `Free`, whose answers the
fixed-round `to_clone` selection discards. All `Global`/`Refused` sites remain
in source order. Existing opt-in profiler markers identify each retained
caller/callee query. No cache scope, placement rule, syntax or downstream
admission check changes. Skipping an irrelevant query may avoid an incidental
exception that previously rolled this optional pass back; malformed-input
exception identity is not claimed. The existing full layout regression suite
passes in **1.0548975 seconds**, including clone naming, transitive calls,
unchanged single-family sources, generated-QEC readback and 39 refusal controls.
The build passes in 9.4783945 seconds. Receipts use `PinnacleCloneDemandBuild`
and `PinnacleCloneDemandTests`; these establish regression behavior, not a
whole-source speed improvement.

The actual `44b92973` run, `PinnacleCloneDemandSites254`, completes its first
assignment in **571.422 CPU seconds** with the same 62,330,452,593 allocated
words as the preceding assignment. Demand collection takes **416.016 CPU
seconds**, versus 507.000 in the prior run. Its largest retained queries are
the two `pnTailPhase` calls to the specialized release helper (35.094 and
33.531 CPU seconds); the receipt records the full names and next four costs.
The trace then enters `clone-synth-assign` directly, without another cloning
round. The owned process is stopped deliberately during that repeated
classification at `pnReverseHalfB`: **1,072.9944629 wall seconds**, last
monitor CPU 1,060.484375 seconds and peak working memory 455,802,880 bytes.
A separate pre-stop sample is 1,060.671875 CPU seconds. Exit -1/interrupted;
no site-fact snapshot or banked result. This is a phase-cost comparison, not
a completed full-source speed measurement. Binary SHA256 is
`309178f3a6d56cd93502a1092de2445514781b816aeffe6c223ac33cf21772fa`;
the original `44b92973` launch provenance is retained.

The synthesis phase now reuses the completed final-round assignment only when
cloning terminates normally without changing that source. The handoff checks
physical identity of the source and layout plus unchanged ambient facts,
source-contract hook, site-fact hook and clone origins, all captured before
the assignment. Exhausted rounds, exception rollback or a changed context
retain the existing fresh assignment. No global cache, syntax or admission
rule is added; synthesis still checks every axis, family and naming collision.

The ordinary multicode suite passes in **1.1233682 seconds** after a
7.5204996-second build. The existing `synth_multicode` suite passes in
**1.3665301 seconds** after a 6.4818856-second build, using its existing Yoked
fixture. It records three `clone-synth-assign-reuse` events and checks copied
bodies/formals, QEC readback, System calls and cross-family refusals. Receipts
are `PinnacleAssignmentReuse{Build,Tests,SynthBuild,SynthTests}.log` in the
retained scratch directory. The duplication guard passes all ten categories
in 22.2 seconds. These are regression results; the production measurement on
this revision is recorded above.

Completion remains **37.5% (3/8), change 0 percentage points**.

### Corrected power-product call placement (18 October 2026)

The current authored source uses the existing `pnProduct` wire map for the
reverse-layout power-product preparation and release calls. Each unchanged
shared helper sees local address wires `[0,k)` and product wires `[k,k+2^k)`;
the map places those wires into the intended physical banks. This satisfies
the helper's local ordering and width without changing its definition.
`pnPhase` now states the physical reverse-layout separation and total-width
bounds already required by all current callers. All six release-record
arguments are unchanged; ordered tail-phase calls are unchanged.

The existing map harness reads the actual source and passes 22 phase placements
and 18 release-call placements against the previous physical operation traces,
including record reads/writes and a displaced-record negative control. The full
source scope check passes with **177 mapped calls and 1,977 visited nodes**.
The canonical `--jones` compiler run passes source checks, generated parser
readback and unchanged-include checks in **2.4344552 seconds**. Its generated
logical stage is installed byte-identically through the shared stage writer:
**3,799,911 bytes**, MD5 `cc7d27dd9ab1fc53b7d077af2d6f5a3d`, SHA256
`ae2a8cace3dafcbd8ee5ac50830cb2406b49a14686ad2f38b50ced36dd935a55`.
The authored stage is 18,830 bytes, SHA256
`fc680b2b07965948ebfef9187ef692bf5be7b76acf7b357b5f537afc818a902f`.

Regeneration also includes the previously authorized empty-arm allocator fix,
so generated expression sizes and private-address spellings may change beyond
the eight mapped call sites. File-size reduction is not a resource-cost result.
The repository duplication and layout guards pass. The layout guard checks four
older paper-folder inventories and stored VM receipt consistency; it does not
re-execute those VM results. Shared-reader installation verifies the corrected
stage's exact bytes separately.

The corrected complete logical stage also **passes single-family GB254 native-QEC
generation and built-in parser readback**, exiting normally in
**232.6381575 seconds**. The run uses the existing extended catalog, `w1=7`,
entry contracts, rotation synthesis and merge windows, without the bank layout.
It emits **55,347,652 bytes** to `PinnacleMappedProductsNative254.qec` in scratch:
MD5 `f5e23b4e245ae0eec5d5f23a2e16bf45`, SHA256
`0d98023a47c10ef8a94d9fce2bc9d6da8e3cbdc253eab7eb25ee93bb48e3cdb0`.
Source/catalog immutability checks precede writing the artifact.

The output has 54 source gadgets and carries requirements on 48. There are
**1,014 native measurement sites**: 57 dispatched source sites with 798 residue
arms, plus 957 fixed singleton sites. The arms are not additional sites.
**955 serial merge sites and 668 layout obligations remain**. These are static
body counts without call/loop expansion; changed source inlining prevents a
direct coverage comparison with the preceding 942/889 or PBC 1,089/1,034 rows.
Two synthesis requests use five existing word-policy items, retaining the
original truncation/error obligation and printed rich-predicate projection gaps.

This refreshes milestone 3 for the corrected source. Whole-file surgery admission
was not repeated, and this single-family artifact does not establish the paper's
banked architecture, System schedule or VM resource point. Earlier QEC/PBC,
physical inventories and Lean build receipts retain their stated preceding
fingerprints. No new whole-program semantic proof is claimed. Completion remains
**37.5% (3/8), change 0 percentage points**.

### Opt-in PBC variant of the complete authored source

The existing mapped-source driver now accepts `--jones --pbc`. It uses the
ordinary source checker, map normalization, Jones lowering and resource
assembler, then reuses signed `Pbc_frame` transport and the external CCZ
protocol already used by Beverland. Only a unique, exact generated Jones
helper is eligible. Its three source wires must be proved distinct; the
Toffoli interface uses Z/Z/X axes. Aliasing, changed or duplicate helpers,
unsupported mappings and unknown call interfaces remain explicit boundaries.
No source syntax or new evaluator was introduced; the default logical stage
is byte-identical.

The complete scoped logical generation succeeds in **67.7956091 seconds**:
169 mapped calls, 1,863 visited source nodes, 52 emitted gadgets and
6,604,678 output bytes. Four exact Jones calls are externalized and two
symbolic rotations use the existing ordered synthesis words on private
ancillas. The generated stage has MD5 `f9e9a3a2f4dd5f4395844e94fd81c039`
and SHA256
`cf07b0363749c2fb4775d00e80124a17cb0a4f8fb108d58dd6a0723dfec9c0be`.
Parser readback and unchanged source-closure checks pass. The canonical
installed source and QPPM were not changed.

The emitted-body inventory still has **850 Q-only quarter sites in 28 bodies**
and **three additional mixed Q/Anc quarter capsules touching data**. Eight
bodies still reference the original Jones helper. These are static inventories,
not executed gate counts or a complete PBC claim. The mixed inventory broadens
reporting only; it does not enable ancilla-frame transport. The scoped word
policy covers depths 1–32 and uses an empty word outside that range. Its
original quantitative synthesis/truncation error expression remains an
undischarged obligation, even when the expanded primitive stage reports zero
`synthEps`. The exact expression is preserved in the direct compiler receipt.

The existing PSSPC harness passes 51,798 checks, including exact-Jones,
identity-frame, alias, mapping, helper-identity and mixed-inventory cases.
Default Pinnacle regeneration and Beverland's exact PSSPC stage check pass.
The focused tests exercise the transformation's admitted scope; they are not
a full compiler-correctness proof, physical packing result or resource verdict.

The complete scoped PBC stage also **passes standard native-QEC generation and
whole-file surgery admission**. With GB254 distance 16, public `w1=7`, the
extended code catalog, `--requires --entry-contract --opt synth-rotations
--opt merge-windows`, and a single data family, preparation exits 0 in
**308.9582963 seconds**. Parser readback precedes writing **84,154,159 bytes**;
MD5 `9020aa1cbbc6bd0bc748d7ce836e506e`, SHA256
`61cd54af430533cc3f19376d00ac5d178554eda1665c381b6fad322f5a16766b`.
Existing `surgery_certificate.exe --qec` accepts all **53 gadgets and 56 surgery
declarations** in 14.0828746 seconds.

Native selection reports **1,089 source sites**: 49 dispatched sites with 686
residue arms and 1,040 fixed singleton sites. There are **1,034 residual serial
merge sites**, with no additional exact postpass sites. The source-derived
PBC variant has a different static-body denominator from the earlier 942/889
installed-source diagnostic; these numbers do not show a dynamic resource
improvement. The entry carries 59 readable clauses, 48 gadgets carry
requirements, and **588 layout obligations** remain. The synthesis prepass
finds zero remaining rotation requests because the scoped words are already
present. It does not discharge the original source error budget or the rich
source-predicate projection gaps.

The artifact remains in scratch as `PinnaclePBCScopedNative254.qec`. It is a
complete-source single-family diagnostic, not the banked paper implementation,
an installed full QEC stage, or a full System/VM result.

### Final banked/native outcome at `2968e818`

The bank-layout run now reaches an actual terminal result: **exit 1 after
2314.2329511 seconds, without QEC**. It uses the source-grounded
Memory/Processing layout, public `w1=7`, the extended sparse-provider catalog,
entry and synthesis options, `clone-by-value` and `merge-windows`. The frozen
binary includes scoped successful family-resolution reuse; the later
`7044787f` move of that reuse before address conversion is not in this binary.

Two selection/record-retention attempts complete. The final refusal follows
`qecEntryContract0 -> pnAllPrimes -> pnPrimeStep -> pnLoop1 -> jonesFourT`:
**the compiler cannot establish a single code family for wire `jB`** in the
reachable generic Jones helper. This is the current full-source refusal;
the earlier focused `pnLoop1` selector success does not imply that all callee
operands are placed. Selection can preserve an unresolved operand for later
refusal, so phase completion was not admission. The process completed
naturally, without a time-budget stop. No banked surgery admission, System
listing or VM result was produced.

### Source-linked bank assignment diagnosis (18 October 2026)

The actual-source `multicode_layout --pinnacle-sites` path reuses entry wrapping,
`w1=7` specialization, rotation synthesis, the declared GB catalog,
`clone-by-value`, family cloning and ordinary source admission. It inspects
reachable Jones callers without QEC allocation. At the pre-fix checkpoint it
exits normally in 300.7461942 seconds; the prefix contains 91 source gadgets and
five synthesis items. Three and six call-site rounds leave the same missing
facts, so increasing the iteration count does not address the refusal.

Two concrete expressions explain the remaining generic Jones facts. A
`powerProduct` loop keeps its formal bound `k` even when its callers pass closed
parameter expressions. The gradient preparation call uses the same quotient
`(m + 3*i + r) / m` in a selector and an address multiplier, for `r=0,1,2`;
proving that quotient is one requires the existing loop and geometry bounds.
Neither diagnosis permits choosing an arbitrary bank or missing parameter.

The inspection also exposes a separate source-contract issue:
`pnAccumulate` calls `pnPhase(w4,pnB,pnA)` with identity placement, and `pnPhase`
passes those ordered bases to `powerProduct`, whose written precondition uses
`addrBase + k <= ppBase`. The actual processing geometry has `pnB=pnA+D`.
The shared helper's logical width `ppBase+2^k` also excludes those higher
address wires, so merely weakening its ordering precondition would be
insufficient. The corrected mapped-call stage above addresses this authored
source issue; the diagnostic in this section predates that correction.
The hook at this checkpoint preserves the original names while normalized formals have
new names; it does not establish the needed instantiated precondition. That
mismatch is not used as evidence for a bank assignment. A successful compiler
artifact will still require correct source-call contract admission before it
can count as a full paper result.

The narrow relevance reuse is user-authorized and uses existing options. The
natural-index fix establishes divisor positivity and the exact numerator
interval before replacing a quotient by zero or one. Its focused harness
initially passes in 16.0788149 seconds, including all three gradient bank selectors
through `Code_layout.resolve`, missing-bound/zero-divisor refusals and 152
evaluated interval instances; the existing arithmetic regressions also pass. The final rule restricts this
new search to non-literal denominators and reuses exact quotient decisions only
within one unchanged hypothesis state. Its focused harness passes in
11.4768795 seconds, retaining all three gradient selectors, literal-divisor
handling and context-isolation controls. The shared multi-code harness passes
with the loop-bound relevance change, including retained caller-local values,
options-off behavior and its existing refusal controls. An earlier source
diagnostic was stopped during family-cloning setup after 1061.8246405 seconds;
it supplies no final bounds or QEC verdict. The profiled replacement completes inspection (exit 0) in 450.1305567 seconds
with the optimized checker and ordinary three inference rounds. It retains
only **one of the six required generic Jones Processing bounds**, `m <= jB`.
The first unresolved callers are `pnLoop1` for `m <= jA`, `pnReverseStep` for
`m <= jTarget`, a specialized `powerProduct` with `i < w4/2` for both
`jA+1 <= pnTop` and `jTarget+1 <= pnTop`, and `pnAccumulate` for
`jB+1 <= pnTop`. Exit 0 is completion of inspection, not admission.
No further full banked compilation is launched from these facts.
This run uses the 5,001,542-byte logical stage preceding the mapped-call source
correction; its results must not be attributed to the corrected source.
Overall completion remains
**37.5% (3/8), change 0 percentage points**.

### Earlier compiler and component evidence

The preceding bank-layout run at `691ee675` completes family cloning, call-site
fact inference and final family placement. Exact call-site result reuse cuts
the first placement pass from 205.485 to 82.344 CPU seconds; subsequent fixed
point rounds report 0.000 CPU seconds at the profiler's resolution. Total
cloning is 240.594 CPU seconds, site facts 33.390 and final placement 72.719.
The remaining delay is after placement; the current markers do not distinguish
selection from resolve/allocation. The run was explicitly stopped after
924.2308484 wall seconds, without QEC. This is an incomplete bounded run,
not a compiler refusal, successful banked artifact or paper resource verdict.
No native graph selection was enabled for this separate layout diagnostic.
The successful 942-site single-family result and helper VM receipts retain
their separate scopes.

The existing actual-source harness now also selects the unchanged `cxCascade`
helper with `--cascade-source FormalRV/Audit/Pinnacle/Pinnacle.qppm`. Its
diagnostic caller is `cxCascade(2,1,0,1,14)` with `q=28`, `c=0`: two disjoint
GB254 data blocks, not the paper's mixed memory/processing layout. The source
body and symbolic loop are retained, and its readable precondition is carried
with the existing entry dimension binding `dim=28`. Three private X readouts
select the exact single-slot graph provider; three joint measurements remain
serial canonical merges. Those joint measurements retain the existing
commuting-required source side condition. No multi-slot graph admission is
claimed.

This run emits 82,048 QEC bytes, MD5 `1f796d396602f58d7ac32631b43e37f4`, and
passes the existing surgery admission. Its three graph sites reuse one
283-row extraction unit, rather than emitting 849 distinct checked rows.
System proves 905 allocation separations and 19 decode-readiness obligations
over 15 decode bands, with none open; C4 checks 11 units, C6 checks 89 scheduled
segments and 8,476 span ends, and C1 reports no fallback or qubit-bound
violation. The round helper exports syndrome records for its caller to decode.
The independent VM returns `RESOURCE_VALIDATED` with full resource validation,
required contracts and compositional allocation: **1,073 physical qubits** and
**8,508,500 ns** as upper bounds. All record/routing diagnostics are zero,
including uncompared record pairs and untracked ports.

The cascade run uses the existing 10,000-qubit fixture machine plus a test-only
`factory_y` contract: 254 output qubits, two workspace qubits, 500 ns minimum
latency, one gate and one decoder, 8 bits/us classical bandwidth and 2 qubits/us
routing bandwidth. The non-width service values reuse the existing entry
contract regression fixture; 254 is the actual encoded-block width. The
machine's 135,000 ns magic-state hold remains in force. These values are not
published Pinnacle services or a model of its resident shared engine. The
listing explicitly declares `maintenance none`. It is 636,460 bytes, MD5
`7dbc715805f2f603df4751bca2816058`; the compiler harness takes 5.7671818 seconds
and the independent VM 0.5498615 seconds. Exact commands and binary/listing
hashes are retained in [DirectCompiler.log](DirectCompiler.log). This is a
full-stack component result under explicit test services, not a whole-paper
resource result or a quantum/noisy-decoder correctness proof.

The actual parsed `mzDescending` helper now reaches System through the shared
compiler with all fourteen GB254 residue protocols. Its complete symbolic loop,
source outcome stores and outcome-conditioned resets are retained. The existing
`pinnacle_code_cases.exe --readout-source FormalRV/Audit/Pinnacle/Pinnacle.qppm`
mode selects the helper from the real stage; it uses an explicitly diagnostic
caller (`W=15`, `base=13`, `stride=1`, `cb=28`, `q=28`, `c=43`, `read=28`) and the
existing 10,000-qubit fixture machine. This covers all residues and the block
boundary without replacing the helper body. It is component evidence.

The emitted QEC has 88,733 bytes (MD5
`9ab8877a37ca7296857f79e2b8c2d9c3`) and no serial canonical merge. C2 checks
3,962 extraction rows across fourteen round units; L2 has seventeen matching
census entries and none exceeding the QEC demand; L3 proves all 42 decode-band
readiness obligations; C4 checks seventeen units and all group bounds; C5
proves 101 allocation separations with none open. C6 checks 85 segments and
34,118 span ends with none unproved. C1 reports neither capacity fallback nor
a qubit-bound violation. The fixture schedule ends at 8,841,400 ns; this is not
an estimate of the paper's hardware runtime. The fourteen round helpers export
syndromes to their callers, where they are decoded.

The independently built OCaml resource VM accepts the complete emitted
helper diagnostic listing with `--validate-resources --require-specs --provenance`:
**`RESOURCE_VALIDATED`**, compositional allocation lifetimes checked,
**819 physical qubits** and **8,841,400 ns** as upper bounds. All called gadgets
have checked contracts; no gadget is unreached. Routing, unwritten-read,
read-before-decode, undecoded-syndrome and record-rewrite diagnostics are zero,
with no untracked ports or uncompared record pairs. The listing explicitly
states `maintenance none`; the fixture excludes background memory upkeep.
This is full-stack execution of the actual helper under the stated caller,
not a full-paper resource result or a proof of noisy fault tolerance.

The final System listing is 2,461,914 bytes, MD5
`a26be9c6a1ae4ba825bbbcddc08990f9`. The source helper, all contracts and physical
bodies were emitted by the existing compiler. The VM result, command and
binary/listing hashes are retained in [DirectCompiler.log](DirectCompiler.log).
The diagnostic exporter uses the same layout-aware printer as `qec_sys_staged`;
without that layout, the VM correctly refused the missing maintenance mode.

The shared measurement planner now selects the checked graph body before
forming loop pitches, call summaries or outcome bindings. Both lowering paths
read kept source outcomes through existing source cells, including selected
Paulis and parity readers across calls. Each residue arm stores its actual
graph outcome there. The existing physical/syndrome/record relocation paths
now relocate surgery fields in their own namespaces, and the existing resource
census includes split-readout bits. Source indices remain absolute. This
supersedes the previous late body replacement and its private-band overlap
restriction rather than retaining a second implementation.

The backend still recognizes complete finite zero/one-trip partitions as
existing `Cases`, sharing the maximum workspace. Both lowering paths pass the
focused surgery tests, ordinary measurement-manifest tests and incomplete
catalog/synthetic-record refusal controls. The actual helper rerun takes
6.4679612 seconds through System, then 1.0312085 seconds in the independent VM.
The helper resource bounds above are unchanged. No new syntax or paper machine
inputs are introduced. The subsequent private-singleton extension uses the
same planner for literal logical-ancilla X/Z targets and ordinary one-bit
private outcome bindings. Both lowerers pass the focused source-result,
readback-admission and logical-port relocation tests, including unchanged
inherited ports. Anonymous internal measurements, selected targets, symbolic
logical-ancilla indices and arbitrary multi-factor products remain outside
this extension.

The complete-source run at `31f32476` passes with **51 native measurement
sites and 714 exact residue arms**, up from 8 sites and 112 arms at the previous
checkpoint. The existing top-level pass also retains 65 authored graph sites;
residual serial merge sites fall from 1,758 to **1,715**. These are static
lowered-body counts, not executed RSA operations. Standard compilation and
parser readback finish in 553.2501847 seconds, producing 54,752,123 bytes.
The shared surgery certificate accepts all 54 gadgets and 56 declarations in
8.9860848 seconds. The source still uses the single-family assignment and
retains 580 layout obligations, 48 gadgets carrying requirements, two symbolic
rotation requests and the known source-predicate projection gaps. The mixed
QEC stays in scratch; it is not a complete paper-faithful System/VM result.
The exact commands and fingerprints are in [DirectCompiler.log](DirectCompiler.log).

The preceding complete-source run at `9b5ad387` succeeds: **eight native source
measurements become 112 exact residue arms**, alongside the existing 65 graph
sites. Serial merge sites fall from 1,766 to **1,758**. The standard compiler
emits 41,209,689 bytes in 535.8556171 seconds with parser readback and exit 0;
the shared surgery certificate accepts all 54 gadgets and 56 declarations.
These are static source/body counts, not execution counts. At that checkpoint, eight other units
retained widened serial bodies because private record reads could not be
proved separate from replaced outcome bands. Early provider selection replaces that postprocessing restriction; the
current complete-source coverage above records the resulting improvement. The complete source still
uses one code family, retains 580 layout obligations and has no full-program
System/VM admission. The successful helper VM result above has its own scope.

The preceding complete-source run passes the standard compiler with the
extended GB254 catalog and `--opt merge-windows` at `3464e518`: **65 exact
sparse-provider sites** across nine helpers, with **1,766 serial merge sites
remaining**. These are static sites, not executed gate counts. The run exits 0
in 510.3209236 seconds and parses its 41,022,075-byte QEC output back before
writing. It retains 54 gadgets and 580 layout obligations. It uses a single
family, so it does not establish the memory/processing split. The mixed
implementation stays in scratch; the 65-site result is QEC coverage, not a
full physical schedule or VM result. The complete receipt and hashes are in
[DirectCompiler.log](DirectCompiler.log).

The existing surgery admission checker also accepts the complete generated
file: all 54 gadgets and 56 surgery declarations, exit 0 in 5.27 seconds.
This checks the surgery portion of the artifact; System scheduling and the
resource VM were not run on the whole file. Reproduce with
`surgery_certificate.exe --qec PATH`.

The selector regression matches the exact source AST, including
`pnA + (t - 13)`, and retains all three enclosing loops. The existing
`multicode_layout.exe --pinnacle-selector FormalRV/Audit/Pinnacle/Pinnacle.qppm`
mode now proves both bounds and the Processing-family assignment with the
15 geometry facts and with all 76 facts of the actual source contract.
The shared `Code_layout` wrapper first tries only supplied affine hypotheses,
then falls back to the complete context using the same natural-index checker.
This prevents unrelated nonlinear facts from exhausting that bounded search;
no new assumptions, syntax or inequality rules are introduced. All 39 existing
layout refusal controls pass. This focused result alone does not establish
complete banked compilation; the full-source outcome is recorded separately.

The affine-fact bank-layout retry used the source-grounded Memory/Processing
layout, public `w1=7`, entry/synthesis options and `--opt clone-by-value`.
It reached 91 source gadgets and family-aware lowering, then was stopped after
2716.7121179 seconds (45 minutes) without producing QEC. This is a deliberately
bounded execution attempt, not a compiler refusal or a successful banked result.
The exact selector now passes with all 76 source facts; complete banked
compilation remains unestablished, with compile time an open practical issue.
This run did not enable native graph selection; the successful 51-site
single-family result above is a separate run.

The coordinated sparse-provider integration now passes the standard compiler
on the actual GB254 declared Z0 seed: QPPM lowering, exact provider selection,
QEC serialization/admission and System C2/L3/C4/C6 checks. Its extraction has
254 parent, 16 vertex and 13 cycle rows, with 28 edge-qubit readouts and
physical recovery. The existing `pinnacle_code_cases.exe --providers` completes
in 3.39 seconds; all 28 declared single X/Z providers round-trip. This uses the
existing fixture machine solely to exercise compilation. It supplies neither
the paper's service settings nor a full-program VM result.

The shared surgery-certificate, surgery-window and staged-window harnesses
also pass, including malformed graph/band controls and legacy protocols.
The [System guide](../System/README.md) records the precise supported shape,
serialized protocol selection, joint decoder requirement and remaining scope.
No language syntax was added. The generated code catalog now retains all five
code families and adds 28 GB254 parts with 28 systems (114,612 bytes,
SHA256 `ac1204eb79442efbc5a3107e19063d975c3985eda2dd7d912a4c96b1ae750597`).

The earlier bank-layout full-source retry at `53467af1` exits 1 after
1266.9051819 seconds with no QEC artifact. It still refuses the 16-term
`pnLoop1` selected address reported at `08cf1d49`. Although the focused
arithmetic/layout regression passes with its explicit hypotheses, the actual
source context has not been shown sufficient. This run precedes the sparse
provider changes and uses the earlier codes-only catalog. Its exact invocation,
catalog fingerprint and complete output are in [DirectCompiler.log](DirectCompiler.log).

The source-grounded two-bank layout was also attempted at checkpoint `5b1041c3`,
with public `w1=7` and otherwise symbolic parameters. The compiler exited 1
without producing QEC: `cxCascade`'s control wire could not be assigned to a
single bank. This helper legitimately serves both memory-to-processing and
processing-only calls, so its generic control formal has no universal bank.
The [layout guide](../Inputs/README.md) and [compiler receipt](DirectCompiler.log)
record this concrete placement limitation. This does not invalidate the earlier
single-family diagnostic below, and that diagnostic does not establish the
paper's separate banks.

The existing call-site analysis now reuses bounded footprint endpoints to propose
base-plus-loop-length bounds and exact upper endpoints with global bases. It still
requires the existing inequality prover to establish each bound at every reachable
call. The focused multi-code test passes, including correct mixed-bank loops and
refusals for overruns, incompatible calls and caller-shadowed globals (38 refusal
controls in the existing suite). Endpoint discovery excludes undeclared names and
residual loop names and preserves natural subtraction. This compiler improvement alone does not establish whole-source admission.

The complete-source retry at `219d11c7` uses the same GB254 bank layout,
`--specialize w1=7 --requires --entry-contract --opt synth-rotations`, and
`--opt clone-by-value`. It reaches 91 gadgets before family analysis but exits
1 without a QEC artifact. Exact endpoint inference retains five call-site facts
for `cxCascade__tBase_e4d7e13`, compared with three in the `700d81af` run that
refused its processing target `pnR+i`. That run's refusal moves past both that
operand and the earlier `cBase+i` to a compact register-selector expression in
`pnLoop1`. This was the next observed compiler boundary at that checkpoint;
neither the entire cascade nor the banked program was established.
The [compiler receipt](DirectCompiler.log) records the outcome; the raw log is
`compiler/_scratch/audit-continuation-20261017/PinnacleBankEndpoints254.log`.

Checkpoint `08cf1d49` extends the existing shared `Gexpr.fold` division rule.
In the reported selector, both `7/denominator` and `13/denominator` have
denominator `14 + (D - 1 - i)` over natural indices. A bounded scan validates
natural literals, variables, addition and truncated subtraction and supplies
a conservative additive lower bound. When that bound exceeds a literal
numerator, the quotient reduces to zero. The exact failing address now folds
to `pnA + (D - 1 - i)` in the existing OCaml arithmetic test.

Unknown constructors, negative literals, insufficient bounds and scan-budget
exhaustion leave the quotient unchanged. Both operands are folded first, so
existing constant-overflow refusals are preserved; the bound saturates instead
of wrapping. This is a natural-expression rewrite, not a guarantee that native
witness evaluation has identical overflow behavior at every symbolic valuation.
The focused test covers the source selector, equality and zero boundaries,
unsupported and signed terms, overflow and a shared expression DAG. The standard
`prepare_qec` executable builds successfully. This change uses no paper-specific
simplifier, source-stage rewrite or new syntax; the other session's memoization
section is untouched. It does not establish every selector or a full-paper result.

The subsequent complete-source run at `08cf1d49` finishes after 767.1283806
seconds with exit 1 and no QEC output. It uses the same bank layout and options,
again reaches 91 source gadgets and retains five facts for
`cxCascade__tBase_e4d7e13`. It passes the fixed-selector failure from
`219d11c7`, then refuses another selected-register address in `pnLoop1`.
Writing its repeated natural expression as
`t = sum(r=1..16, 1 - (i % 2^r))`, the address selects among `pnR+t`,
`pnB+t-7` and `pnA+t-13`. Family resolution for this address remains open.
No full-cascade, banked-program or physical-provider admission follows.
[DirectCompiler.log](DirectCompiler.log) retains the exact command and raw
output from
`compiler/_scratch/audit-continuation-20261017/PinnacleBankDivision254.log`.

The earlier standard OCaml `prepare_qec` run processed the complete
installed Pinnacle QPPM source in a single family with the actual `PinnacleGB254 [[254,14,16]]`
catalog and `--requires --entry-contract --opt synth-rotations`. It emits a
40,947,470-byte QEC file with 54 gadgets: the original 48, one entry wrapper
and five rotation items. Parser readback passes and the process exits 0.
[DirectCompiler.log](DirectCompiler.log) retains the invocation, output and
scope; the full run log is
`compiler/_scratch/audit-continuation-20261017/PinnacleEntrySynth254.log`.

The entry wrapper carries 59 readable program clauses, binding semantic `dim`
to `pnTop + (pnTop + pnRecords)` from the parsed QPPM `q+c` headers. This is
the existing program-contract logical width, not a physical capacity or an
invented machine input. Original gadget contracts retain their dimension
scopes. Two synthesis requests over one axis produce five item gadgets from
the existing certified Clifford+T word policy for depths 1–32; deeper
requests use empty words under that policy. These items are consumed by the
System walker. The two `ppmrot` requests remain represented in QEC, and this
compilation does not establish the full algorithm's approximation bound.

This remains an incomplete full-stack audit. The output is retained only at
`compiler/_scratch/audit-continuation-20261017/PinnacleEntrySynth254.qec`.
It declares generic `canonical_product` merges with `distance=unclaimed`,
reports 580 layout obligations, carries readable requirements on 48 gadgets
and retains two `ppmrot` sites. Seven warning lines identify four distinct
source predicates outside the QEC precondition language: three program-table
predicates repeated on the entry wrapper and one `gQftMeasure` disjunction.
Complete source-contract transport remains open despite the newly carried
readable entry clauses.
No paper-faithful QEC/System listing, full machine/engine implementation or
resource-VM verdict is established. No new language syntax is used.

The earlier direct run without these options produced the 40,860,916-byte,
48-gadget `PinnacleProduction254.qec` diagnostic, with SHA-256
`b012634012ed8b7ed617727e6b80f2db5b985d62557b35a74d180ad49412d648`.
Its separate entry-wrapper attempt refused the unbound semantic `dim`; the
new logical-width binding resolves that specific refusal without weakening
the source clause. The existing declarations-only catalog is read through
the shared code parser, and the malformed-catalog negative control remains
evidence from that earlier checkpoint.

The earlier 2026-10-18 executable checkpoint adds explicit Q/Anc operand placement,
symbolic C/M record destinations, a complete source-linked measurement
inventory, in-block Y resets and physical composition of the actual Jones
helper under explicit entry conditions. The OCaml build and the full
distance-10/16/24 physical test suite pass ([test output](PhysicalTests.log)).
The installed QPPM bytes are unchanged. All 1,821 static measurement
sites are inventoried against the independent AST census; none is silently
treated as a fully placed execution. The checked source readout retains its
symbolic record destination and passes 560 physical check rows. See the
[QEC guide](../QEC/README.md) for counts, tests and remaining boundaries.
No new Lean proof is claimed at this checkpoint; the joint Lean receipt below
belongs to the previous proof checkpoint.

[ArtifactIdentity.json](ArtifactIdentity.json) records exact joined-byte paper-stage
fingerprints and explicitly LF-normalized shared/compiler-source fingerprints.
It is a provenance record, not a verification certificate or a complete concrete
input snapshot.

| Check | Result and boundary |
|---|---|
| Direct standard full-source compilation | At `31f32476`: extended GB254 catalog, 54 gadgets (48 original, one entry, five rotation items), 54,752,123-byte QEC; parser readback and exit 0 in 553.2501847 seconds. 51 native measurement sites/714 residue arms plus 65 authored graph sites, with 1,715 residual serial merges. Whole-file surgery admission passes. Output stays in scratch with 580 layout obligations, two retained rotations and source-contract projection gaps |
| Entry contract and synthesis reuse | 59 readable program clauses carried with semantic `dim` bound to parsed QPPM `q+c`; original gadget scopes unchanged. Two requests over one axis use five System-consumed synthesis items, depths 1–32 and empty words beyond that depth. No whole-algorithm error or physical-resource result |
| Authored serial source | Existing source checker and opt-in mapped lowering pass; imported arithmetic is reused by member path |
| Lean source checks | Previous joint target build passed before the mapped-call correction, exit 0, 4,251 jobs, including all thirty-six compact-lookup proof gates and the shared record-rank/fanout proofs with standard axioms only; complete paper correctness remains open |
| Existing-map normalization | 169 calls inlined, 1,863 AST nodes visited; source checks, generated parse and unchanged include-closure checks pass |
| Map regressions | Measured-adder placements, record addresses, nested scope, ambient-capture refusals, affine identity and explicit refusals pass; no general Lean pass theorem |
| Jones four-T | Exact coherent primitive proved in Lean with standard axioms only; 16 source Kraus columns, 256 reset/composition branches, four-T accounting, private helper allocation and a missing-correction negative control pass. Compiler rewriting/relocation is not kernel-certified |
| Compact measured lookup | 10,240 signed Kraus-column cases pass; widths 1–8 count/space checks and a missing-phase negative control pass. The parsed release branch has a general coherent channel theorem and retained-record/history corollaries. Source facts prove unique bounded record addresses and identify the enabled cleanup endpoint given a mask's lowest selected bit. The actual shared fanout and every prefix preserve arbitrary coherent families. The source-derived chronological ledger proves prefix freshness and unused-record zero support for the stated history mixtures. The complete authored inner cleanup loop has an exact coherent-pair channel via the shared release-sweep theorem, under explicit quantum layout, fresh-record and live-stack premises. The complete lookup traversal, its actual history invariant and ANF accumulation remain open |
| Finite GB code catalog | Five actual code families; sparse published cyclic seeds at distances 6, 10, 16 and 24; complete logical pairing/orbit checks pass |
| Sparse gadgets | All 12 distance-10/16/24 seed gadgets pass exact expansion, commutation, signed rank and target-parity checks within the paper's footprints |
| Disjoint bridges | Added physical footprints 19/31/51; merged checks and split recovery pass |
| Overlapping logical Paulis | Signed up-to-four-seed composition, physical contractions, parent codespace and all surviving logical observables checked for actual distance-10/16/24 families; wrong-sign and contraction mutations rejected |
| Composed graph boundary | Exact seed cuts and chain dynamic programming establish the stated distance-thresholded boundary bound; this is not a code-distance or noisy fault-tolerance theorem |
| Installed logical readout | `LogicalPaulis.json` records the installed QPPM fingerprint and explicit grounding of its direct `gQftStage` data readout; 560 physical check rows pass C2 validation. This is one actual program node, not the full QFT or algorithm |
| Physical measurement units | Existing C2 check-circuit validation, every-round syndrome addresses, exact returned parity and codespace/logical recovery pass; corruption controls rejected |
| In-block Y reset and logical frames | Logical-Y measurement plus an outcome-conditioned logical X correction; target anticommutation, stabilizer preservation and every spectator's logical X/Z centralizer are checked. Wrong correction and spectator-changing mutations are rejected |
| Actual Jones physical helper | Complete installed helper: 32 Y resets, 72 measurements, 85 Pauli frames and 73 source-record guards. GB254 exits normally after 104 measurement protocols, 38,818 C2 physical rows, C4 routing/lifetimes/bounds and P5 allocation. GB510 completed the same assertions with 74,995 rows, then was interrupted during optional scratch-text rendering; no normal-exit/export claim for that run. Both use an explicit three-block test placement, parent codespace inputs, ideal decoding and four independent preloaded T cells; no engine, paper layout, timing or VM result |
| Physical scheduling | Complete component units schedule with a labeled test machine; this is not the paper's machine or full workload |
| Complete symbolic data-readout loop | The actual retained program call to `mzDescending` lowers without sampling its loop. All 14 GB254 logical residues have checked templates (3,962 C2 rows); symbolic block addresses, C destinations and outcome-conditioned X reset are preserved, and all dispatch arms pass C4/P5. The caller must supply layout, record bounds, codespace inputs and ideal decoding; no full-paper placement or VM result |
| Full paper QEC/System/VM chain | Open; the corrected-source single-family diagnostic has 1,014 native sites (57 dispatched sites/798 arms, 957 fixed singletons), 955 serial merges and 668 layout obligations. No paper-faithful banked `.qec`, `.sysprog` or full VM verdict |

The previous joint build receipt is retained in [Beverland2022/Resource/Reports/LeanBuild.log](../../../Beverland2022/Resource/Reports/LeanBuild.log).

The new symbolic-data route reuses existing desugaring, code-family resolution,
normalizer frames, physical checking and allocation. Regression checks cover
three consecutive blocks, parameter alternatives and measured-outcome guards;
missing or crossing bounds, overlapping physical families, variable capture,
selected operands, unplaced Anc operands and unscoped M records are rejected.
The default distance-10 physical cases and actual Jones source-contract checks
were rerun successfully. The full Jones physical run was not repeated for this
change. Exact output is in [PhysicalTests.log](PhysicalTests.log).

The arbitrary-Pauli physical regressions, placement adapter, new reset/frame
checks and source-linked export were rerun at the 2026-10-18 executable
checkpoint. The new complete Jones-helper regression also traverses the existing
physical routing and allocation passes. Other physical results
and logical-stage generation above remain evidence from the earlier checkpoint.

All ten repository duplication-guard categories pass. The existing audit-layout
check also passes, including source-stage readability and include references.
Its detailed paper-root inventory is fixed to the four older audits; the two
new roots were separately inspected for the same organization. Stored VM
receipts examined by that layout check were not re-executed, and are not
Pinnacle results.

The source map normalizer now refuses a confirmed scope mismatch: a callee's
unpassed scalar reads are evaluated in the caller environment by the Lean source
semantics. Alpha-renaming must not turn a shadowed caller value into a global value.
Direct, transitive and retained-affine capture cases are rejected before rewriting;
explicit parameter passing remains supported. The installed Pinnacle source passes
this guard, with the same 169 inlined calls and 1,863 visited nodes.

The generated logical stage now uses a scoped four-T Jones helper, with explicit
stabilizer preparation, reset, and private measurement outcomes. The mathematical
primitive has a checked coherent Lean theorem; the OCaml transformation and its
resource relocation do not yet have a Lean pass certificate. The source's reserved
Jones slot is not reused by the helper, so this lowering does not certify the exact
published workspace. Equation-replay qubit/day results cannot be attributed to it.
One grounded helper call now has a conditional physical implementation; its
four first-use T resets are discharged only by the explicit preloaded-state
entry condition. This is not the shared engine's production or delivery
protocol. PBC transformation, maintained memory, shared-engine delivery and full
physical scheduling remain open.

The source is a parameterized serial slice. Concrete RSA inputs, suitable primes,
generators, discrete-log/CRT/ANF tables, approximation bounds and a composed
semantic proof are not supplied by successful parsing or bounded regressions.
In particular, the source's Fermat congruence alone does not certify that the small
moduli are distinct primes, that their generators have the needed order, or that
the discrete-log/CRT/ANF tables have the intended contents. Those mathematical
input conditions and their transport through the serial program remain explicit
proof obligations. Lookup equalities also do not establish the intended short
discrete-log relation between the imported `baseG` and `baseH` or its analytic range.
The physical components assume parent codespace inputs and a correct decoder
returning cycle-compatible outcomes. Code distance, extraction fault tolerance,
real-time decoder performance and the full error budget remain separate obligations.

The [hardware ledger](../Inputs/Hardware/README.md) retains missing services
explicitly. Published aggregate cycle/reaction times and estimated rejection
rates are insufficient to manufacture a complete deterministic machine contract.

Reproduction entry points, using the repository OCaml 5 environment, are
`map_inline_cases.exe`, `pinnacle_lookup_cases.exe`, `jones_toffoli_cases.exe`,
`pinnacle_code_cases.exe --gadgets`, `pinnacle_pauli_cases.exe --full`,
`pinnacle_pauli_cases.exe --jones-only --source PATH --jones-distance 16`,
`export_pinnacle_codes.exe`, and `export_pinnacle_pauli.exe` under
`compiler/analysis/system_sensitivity`. The semantic guide gives source generation
and Lean build commands; the QEC guide gives export commands and precise scope.
Generated stages must be read through the shared program-stage readers.


The portable next-agent checkpoint is
[the two-paper handoff](../../../Resource/Reports/PINNACLE_BEVERLAND_HANDOFF_2026-10-19.md).
All production runs are terminal; completion remains **37.5% (3/8), delta 0**.

### Admission speed-up (20 October 2026)

`38b17f2f` memoizes the per-access family-bound proofs of the QEC admission (`qec_families.ml`).
At the same flags `prepare_qec` writes a byte-identical QEC (sha1 `ba88aafc`, 54,312,225 bytes);
"admit families" falls from 17,416 s to 3,685 s of cpu, the whole run to 10,591 s wall at 6.6 GB.
The System stage on this QEC with `Inputs/Assumed` is the next step; it was not run (memory).
Completion remains **37.5% (3/8), change 0**.

### The hierarchical runtime and the success rows (21 October 2026)

Completion remains **37.5% (3/8), change 0**: these rows are evidence for the logical layers, not a
milestone.

- **Toffolis as the paper counts them.** Four T gates and one logical measurement per Toffoli, with
  measurement-based uncomputes (main.tex:934). The root `.qppm` uses the four-T Jones gadget. The
  root `.qec` is now installed: 54,312,225 bytes, the 20 October banked QEC with the merged header's
  parameter order.
- **Runtime rows** ([Runtime](../Runtime/README.md)):
  - Program: 47.203 h, pinned, against the paper's per-shot formula at our point, 54.079 h. The
    factors are 5.08 against 6.08 logical cycles per Toffoli (×0.836), a census 4.9% above the
    paper's τ/4 (×1.049, not yet itemized), and overlap (×0.995).
  - PPM: 675.408 h, pinned, ×14.31 the program row. Each Clifford quarter rotation is measured
    here (a `|Y+>` preparation, a joint and a single measurement; 116 joint and 119 single
    measurements per Toffoli), so the path holds 72.4 logical cycles per Toffoli against the
    program row's 5.08. The walk uses three opt-in options (`walk marks`, `wide-parities`,
    `free-table-indices`); with them it takes 5 CPU-seconds after about 570 of planning.
  - QEC (22 October): 689.901 h, pinned, ×1.021 the PPM row. The QEC has the PPM's measurements
    as merges and extracts and the same 7,465,644,225 magic requests, at the same prices except the
    T state (18 µs against 18/0.98). Its wires are the 169 `[[254,14,16]]` blocks, not 2,193 qubits,
    so the merges on one block are ordered: the busiest block is busy 54.3% of the path. Planning
    takes 13,150 CPU-seconds for 943,360 unit instances (native GB surgery, b108ac19; full unit
    keys, 6f9ecc90); the walk takes 23.
  - System (25 October): 13.42 years (423,424,075,527,559,260 ns), ×170.5 the QEC row, RESOURCE_VALIDATED by the strict VM
    (peak 83,596 qubits of 86,031). 99.996% of it is the 29,960 primes one after another, 3.93 h each; 77% of
    a prime is `pnLoop1`'s window lookups, whose table bits take a fixed 4.68 ms slot each. Rounds are
    22.9 µs (surgery 33.9 µs) against the paper's 1 µs code cycle. Four machine services are raised to
    what the schedule holds (classical bandwidth for the tail parities; decoders, reset and classical
    bandwidth for the background maintenance): Inputs/Assumed gaps 4 and 5.
- **Success rows** (`--expected-attempts`, [`Pinnacle.success`](../Runtime/Pinnacle.success)):
  - The paper prints no σ at any point; its formula at our point gives 3.49 shots of 54.08 h.
  - The rows below the paper's model are conditional: the source success is the paper's
    0.99 × (1 − 2·2048·√(4/(2³⁰·14))) = 0.92385 per useful sample, not proved.
  - Synthesis error is 2·10⁻⁹ per rotation request.
  - With the `.qppm`'s measurements and T states and idle over the PPM row: success 0.85736, 1.1664
    attempts per useful sample, 787.8 h; over the QEC row: success 0.85736, 1.1664 attempts, 804.7 h;
    over the System row: success 0.85294, 1.1724 attempts, 137,897 h (15.7 years).
