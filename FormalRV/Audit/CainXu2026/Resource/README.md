# Cain–Xu: resource findings

[Paper guide](../README.md) · [Semantic proofs](../Semantic/README.md) · [System resources](System/README.md)

**Parallel logical arithmetic needs a concrete physical implementation.** This is the main gap between the paper's rate-based 97-day estimate and our explicit LP24 schedule.

## Current evidence, dated 2026-10-13

**The program compiles to a timed listing, and the VM validates it at the paper point: a runtime bound of 2,541 years on 400,371 qubits** (the listing the compiler of `7d81cf63` makes from the one-zone stages, judged by the program's 18 pieces on 2026-10-15; [the verdict](System/README.md#the-verdict-of-the-current-compiler-2026-10-15)). The first verdict was a refusal: the exponentiation's runtime, 3,155 years, exceeded its contract, and the owner raised that limit and the program's. Its lookup is the decoded lookup since 2026-10-11. On 2026-10-12 the installed stages compiled for the first time (7,453,581 listing lines, 13 minutes; [the compile and its report](System/README.md)). The same day the owner chose the program with one address zone, and the resource VM gave its first verdict on that program's listing at the paper point: `GADGET_BUDGET`, `cxModExp` at 99,553,134,567,845,640,000 ns against a limit of 4·10^18 ns ([the run, the binary and what is owed](System/README.md)). On 2026-10-13, under the raised limits (`cxModExp` 10^20 ns, the program 1.01·10^20 ns), the whole one-zone program compiled with `distance-loops` and `call-ranges` was walked on all arms: `RESOURCE_VALIDATED`, runtime bound 99,992,048,350,300,762,000 ns (1,157,315 days), peak 400,371 qubits, one factory in use at a time, no gadget contract inferred ([the verdict and what it rests on](System/README.md#the-verdict-under-the-raised-limits-2026-10-13)). At two reduced points whose runtime fits the old contract the listing of 2026-10-12 is validated to the program's end with the same peak ([the two points](System/README.md)). No listing is installed in the paper folder.

The figures this guide used to quote (571,649.725 days at milestone M6, 64.13 million days for an earlier listing) are of the earlier unary-lookup program. Its listing, its milestone records and the dated gap reports and tools that measured it were removed. The paper-side findings those reports established are the tables below; no runtime, sensitivity factor or attribution of theirs transfers to the current program.

### The runtime against the paper's (2026-10-13)

| Quantity | Value | What it rests on |
|---|---:|---|
| Ratio of the runtimes | ×9,567 | the verdict's 80,178,156,213,617,264,000 ns (listing `04a55745`, 2026-10-15; 3,169 years and ×11,931 for `d6405bac`, 2026-10-13) against the paper's 97 days (`Library/CainXu2026/source/main.tex` l.81, l.228) |
| One Toffoli step, ours against the paper's parallel Toffoli layer | ×87.4 | 3,497,603,000 ns, a trip of `qclaInitG` in `04a55745` and in `d6405bac` (the CCZ state's wait and teleport, 542 ms, then three CNOT fix-ups in series), against 2d = 40 cycles of 1 ms with d = 20 (l.226, l.766); d = 20 is the paper's value for the time-efficient architecture, whose processing codes are not LP24 (l.758), where this program runs 24 rounds per surgery on LP24 (with 2 × 24 cycles the two factors would be ×72.9 and ×163.7); a ratio of two scheduled durations |
| Toffoli-step durations in sequence, ours against the paper's layers | ×109.4 | 2.29·10^10 step durations in the verdict's runtime against 2.10·10^8 layers of 40 ms in 97 days; it holds every difference of structure, above all that each layer's Toffolis run one after another where the paper assumes parallel Pauli measurements on its blocks (≈4·log n layers per adder, l.760); a remainder, not a count of operations |
| One logical CNOT | 985,514,000 ns | a trip of `cxCascade` in `04a55745` and in `d6405bac`; 824 ms of it measure the ancilla block's X representative (1,670 sites) by one controlled gate after another, in each of 24 rounds |
| The same CNOT with the staged option `fan-literals` | 144,724,000 ns | a cut of `cxCascade` (n = 1) from the one-zone cold `.qec` `7c6f8b0a`, compiled with the option (`0ba9eecf`; the C2 fix `da3a508e` emits the same bytes); the option is not in the listing of record, and no whole compile or verdict uses it |

The paper assumes parallel Pauli product measurements on its blocks, one surgery cycle each; it cites constructions for related code families, benchmarked on about ten such measurements (l.228). No construction for LP24 is in this repository.

## Example: fix a phase once

Measuring a looked-up word produces bits $`m_i`$. The correction depends on their combined parity:

```math
(-1)^{\sum_i m_iT_i(x)}=(-1)^{m\cdot T(x)}.
```

Doing a complete address-table correction separately for every word bit repeats the same traversal. The installed source instead forms one parity grid per unlookup. Its semantic re-proof is installed. This fixes an implementation overhead without assuming the paper's high-rate parallel surgery.

## All gap families and their reasons

The categories below are the findings of the gap audits of 2026-10-02 to 2026-10-07, restated for the current program.

### Paper premises

| Gap | Why it matters |
|---|---|
| Benchmark identity | The approximately 10,000-atom title point is ECC-256. The small RSA-2048 point is 11,033 atoms and about 118 years; the 97-day RSA architecture is much larger. |
| Runtime is an adder proxy | The 97 days comes from a serial estimate divided by an adder-only speedup, not a full scheduled execution. Lookup, unlookup, Cliffords, reaction, preparation and QFT need explicit accounting. |
| Small-machine arithmetic | The printed operation mix sums to 48 surgery units where the quoted small-RSA time corresponds to 43. |
| Joint high-rate surgery | Parallel measurements on many logicals in one block require a construction, not just a parallelism parameter. The paper assumes such a primitive; our implementation of it is also unfinished. |
| Code/rate/distance premise | The time-efficient estimate assumes a code rate and surgery time without the concrete code blocks used by this audit. LP24 is our stand-in; stated distance upper bounds are not protection proofs. |
| Logical representatives | Low-weight representatives used to motivate fast surgery rely on unpublished work. Our explicit representatives have large supports. |
| Lookup cost | The paper cites a logarithmic-depth lookup and costs none. Our source now decodes the address in parallel levels, but still writes the table with one fan-out per entry; writing in logarithmic depth needs copies of the output word that the paper does not count. The decoded lookup's listing exists since 2026-10-12 and has no VM verdict yet. |
| Little timing slack | The paper's own adder/factory lower-budget calculation nearly exhausts its per-lookup allowance before omitted work is added. |
| Check ancillas | Counting one check basis reduces space, but reusing its ancillas for both bases costs another reset/readout inside the assumed cycle. |
| Adder workspace | An out-of-place ancilla count is used beside an in-place adder depth; these constructions have different workspace needs. |
| Operation zone | Its size depends on the joint surgery that has not been constructed. |
| Atom loss | Reservoir/reload atoms are not included in the count despite atom loss being a major error mechanism. |
| Classical services | No decoder count or classical-memory budget is given; these are necessary machine inputs. |

### Noise and success premises

| Gap | Why it matters |
|---|---|
| Headline physical error rate | The paper's RSA memory model needs roughly 0.065–0.07% physical error for its 90% criterion, below the headline 0.1%; the convention for multiple shots matters. |
| Memory-only approximation | Once error rates are lowered for RSA, factory-code errors can dominate memory errors because their fitted slopes differ. |
| CCZ output/storage errors | Faulty distilled states and storage until consumption need a place in the total failure budget. |
| Time-efficient success budget | The time-efficient point has no complete error budget tied to its 97-day execution. |
| Code protection | Concrete extraction and logical-operator checks do not establish the claimed fault distance or threshold of the full surgery circuit. |

These are analyses of the paper's model. They are separate from deterministic capacity admission.

### Our implementation and model

| Gap | Status and reason |
|---|---|
| Per-bit phase correction | The old repeated traversal is replaced by the combined parity grid in the source. |
| Unfused lookup | The LP24 stage includes fused fanout with members sharing a block; the old compiler refusal is superseded. This does not implement arbitrary joint high-rate surgery. |
| Serial/heaviest logical ladders | Parallel fan-ladder and scheduling work improves earlier lowering; the remaining physical construction is still much weaker than the paper's joint-surgery premise. |
| Maximum-trip and branch pitches | Newer passes remove some old slack. Factors measured on the earlier program's listings are not gains of the current program. |
| Patch preparation/readout/fixups | Earlier proposed speedups partly relied on a withdrawn compiler fork; hypothetical savings need an accepted full listing. |
| Carry pipelining | The October 4 recipe refused this pass because a required logical read was absent; its status must be checked against a new candidate. |
| Address/workspace reuse | The October 5 layout retained one address zone per serial window and unreused work registers. Its large data count is our layout choice, not a paper lower bound. |
| Exponent/readout choices | The October 5 source retained the exponent register and used more expensive readout/preparation constructions than those assumed or cited by the paper; later changes need a new costed listing. |
| Whole-block outputs | Our CCZ output occupies three LP24 blocks rather than a packed factory-code output; single logical ancillas can also consume a whole block. |
| Factory accounting | The inputs declare a 240 ms batch-derived latency and the paper's workspace. No finished compile or replay uses them yet. |
| Effective parallelism | Having 1,160 factory slots does not establish 1,160 simultaneously useful operations. Consumption and surgery must be scheduled. |
| Finite-machine feasibility | Permissive capacities do not demonstrate a fit on a 102,000-atom machine. Extraction, maintenance, outputs and factory workspace must coexist. |

[Factory derivation and saved inputs](System/Full/README.md)

### Remaining verification work

- Link the generated physical stages to the logical semantic proof; current program/prog-to-QPPM proofs do not establish the full physical listing.
- Close remaining allocation obligations, instantiate all required tables/parameters and replay the full listing independently.
- Evaluate the located-noise counts and rates against the same physical schedule. The current printed logical bound is $`P\ge1-\mathrm{ehTail}-2^{-B}-E-L`$, with $`L=p_LN_L+p_TN_T+p_IN_I`$; it is conditional, not a physical success verdict.
- Implement and audit the separate small-machine RSA and ECC workloads before making claims about those benchmarks.

High-rate surgery windows are installed in the compiler as an optional pass (`docs/design/QEC_TO_SYS_PASSES.md`); they are not a full-paper result. Withdrawn kernel timings, including 186.9 s per lookup-addition, must not be reused.

## Reproduce or go deeper

From the repository root after building the compiler:

```powershell
python scripts/regenerate_paper_listings.py --papers CainXu2026 --out compiler/_scratch/readme-cainxu-20261007
```

With the current options and machine contracts the compile takes 13 minutes and 10 GB; on a machine with about 16 GB free it needs the compiler's heap budget, `FORMALRV_HEAP_BUDGET_MB=8500`, set first. [System provenance](System/Full/README.md) lists its inputs.

| Material | Scope |
|---|---|
| [Logical gadget counts](Logical/Gadgets/README.md), [summary](Logical/Summary/README.md) | Source-level accounting |
| [LP24 and BB18 components](../../Resource/PaperInputs/components/CainXu2026Codes/README.md) | Concrete extraction checks, not full workloads |
