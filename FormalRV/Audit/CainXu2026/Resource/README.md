# Cain–Xu: resource findings

[Paper guide](../README.md) · [Semantic proofs](../Semantic/README.md) · [Current full-program milestone](System/README.md)

**Parallel logical arithmetic needs a concrete physical implementation.** This is the main gap between the paper's rate-based 97-day estimate and our explicit LP24 schedule.

## Current evidence, dated 2026-10-07

M6 compiles the whole program, including preparation, modular exponentiation and readout. Its [saved span calculation](System/Milestones/M6_s2_sccx_all/runtime_at_paper_point.txt) gives **571,649.725 days** on its recorded permissive machine. This is a compiler-checked declared schedule bound, **not a VM result** or a lower bound on the paper. Its report-only allocation check leaves 43 separations unproved.

The [2026-10-05 gap report](Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md) analyzed an earlier listing at 64.13 million days. Its paper-side findings remain useful, but its optimization factors are historical models. M6 already includes the combined parity fix-up, S-CCX selection, fused fanout and newer scheduling passes. Its old gap ladder cannot simply be applied again.

## Example: fix a phase once

Measuring a looked-up word produces bits $`m_i`$. The correction depends on their combined parity:

```math
(-1)^{\sum_i m_iT_i(x)}=(-1)^{m\cdot T(x)}.
```

Doing a complete address-table correction separately for every word bit repeats the same traversal. The installed source instead forms one parity grid per unlookup. Its semantic re-proof and the resulting full compile are recorded in [System](System/README.md). This fixes an implementation overhead without assuming the paper's high-rate parallel surgery.

## All gap families and their reasons

The categories below cover the findings in [the detailed gap report](Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md), with later changes called out explicitly.

### Paper premises

| Gap | Why it matters |
|---|---|
| Benchmark identity | The approximately 10,000-atom title point is ECC-256. The small RSA-2048 point is 11,033 atoms and about 118 years; the 97-day RSA architecture is much larger. |
| Runtime is an adder proxy | The 97 days comes from a serial estimate divided by an adder-only speedup, not a full scheduled execution. Lookup, unlookup, Cliffords, reaction, preparation and QFT need explicit accounting. |
| Small-machine arithmetic | The printed operation mix sums to 48 surgery units where the quoted small-RSA time corresponds to 43. |
| Joint high-rate surgery | Parallel measurements on many logicals in one block require a construction, not just a parallelism parameter. The paper assumes such a primitive; our implementation of it is also unfinished. |
| Code/rate/distance premise | The time-efficient estimate assumes a code rate and surgery time without the concrete code blocks used by this audit. LP24 is our stand-in; stated distance upper bounds are not protection proofs. |
| Logical representatives | Low-weight representatives used to motivate fast surgery rely on unpublished work. Our explicit representatives have large supports. |
| Lookup cost | A cited logarithmic-depth lookup has not been costed in this architecture. The report's residual-factor models therefore remain open, not a refutation. |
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

These are [paper/model analyses](Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md#7-noise-and-success-probability). They are separate from deterministic capacity admission.

### Our implementation and model

| Gap | Status and reason |
|---|---|
| Per-bit phase correction | The old repeated traversal is replaced by the combined parity grid in M6. |
| Unfused lookup | M6 includes fused fanout with members sharing a block; the old compiler refusal is superseded. This does not implement arbitrary joint high-rate surgery. |
| Serial/heaviest logical ladders | Parallel fan-ladder and scheduling work improves earlier lowering; the remaining physical construction is still much weaker than the paper's joint-surgery premise. |
| Maximum-trip and branch pitches | Newer passes remove some old slack. Historical factors from the October 5 listing are not new measured gains for M6. |
| Patch preparation/readout/fixups | Earlier proposed speedups partly relied on a withdrawn compiler fork; hypothetical savings need an accepted full listing. |
| Carry pipelining | The October 4 recipe refused this pass because a required logical read was absent; its status must be checked against a new candidate. |
| Address/workspace reuse | The October 5 layout retained one address zone per serial window and unreused work registers. Its large data count is our layout choice, not a paper lower bound. |
| Exponent/readout choices | The October 5 source retained the exponent register and used more expensive readout/preparation constructions than those assumed or cited by the paper; later changes need a new costed listing. |
| Whole-block outputs | Our CCZ output occupies three LP24 blocks rather than a packed factory-code output; single logical ancillas can also consume a whole block. |
| Factory accounting | M6 used 1 µs latency and the old workspace contract. Current inputs declare a 240 ms batch-derived latency and revised workspace. A new compile/replay is needed; M6's figure must keep M6's saved machine. |
| Effective parallelism | Having 1,160 factory slots does not establish 1,160 simultaneously useful operations. Consumption and surgery must be scheduled. |
| Finite-machine feasibility | Permissive capacities do not demonstrate a fit on a 102,000-atom machine. Extraction, maintenance, outputs and factory workspace must coexist. |

[Factory derivation and saved inputs](System/Full/README.md) · [Space analysis of the older listing](Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md#6-space)

### Remaining verification work

- Link the generated physical stages to the logical semantic proof; current program/prog-to-QPPM proofs do not establish the full physical listing.
- Close remaining allocation obligations, instantiate all required tables/parameters and replay the full listing independently.
- Evaluate the located-noise counts and rates against the same physical schedule. The current printed logical bound is $`P\ge1-\mathrm{ehTail}-2^{-B}-E-L`$, with $`L=p_LN_L+p_TN_T+p_IN_I`$; it is conditional, not a physical success verdict.
- Implement and audit the separate small-machine RSA and ECC workloads before making claims about those benchmarks.

The [parallel-surgery study](Reports/plan_2026_10_06_parallel_surgery/README.md) is design evidence; it is not an installed full-paper result. Withdrawn kernel timings, including 186.9 s per lookup-addition, must not be reused.

## Reproduce or go deeper

From the repository root after building the compiler:

```powershell
python scripts/regenerate_paper_listings.py --papers CainXu2026 --out compiler/_scratch/readme-cainxu-20261007
```

This is an expensive fresh compile with current options and machine contracts. [System provenance](System/Full/README.md) explains why it need not match M6.

| Material | Scope |
|---|---|
| [Logical gadget counts](Logical/Gadgets/README.md), [summary](Logical/Summary/README.md) | Source-level accounting |
| [LP24 and BB18 components](../../Resource/PaperInputs/components/CainXu2026Codes/README.md) | Concrete extraction checks, not full workloads |
| [Milestone logs](System/Milestones) | Completed, refused and stopped compiles with their own inputs |
| [October 5 gap report](Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md) | Detailed evidence and historical sensitivity models |
