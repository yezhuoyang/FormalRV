# Gidney–Ekerå: resource findings

[Paper guide](../README.md) · [Semantic proofs](../Semantic/README.md) · [Detailed evidence](Reports/GAP_AND_SENSITIVITY_2026_10_02.md)

**The gate count agrees closely; the runtime is the unresolved question.** The recorded source has 2.715 billion Toffolis versus the paper's 2.698 billion. The listing of record takes 14.17 days per attempt on the machine behind the title estimate (under the seven-audit standard), versus the paper model's 5.05 hours. The title's eight hours includes retries; these are different quantities.

## Status and interpretation

The [paper point](Reports/PaperPoint) holds the listing of record's machine ([the title machine under the seven-audit standard](Inputs/Standard/README.md)), inputs, compile report and the independent VM's verdict: **RESOURCE_VALIDATED** in the VM's default mode with `--require-specs`, runtime **1,224,263,449,561,664 ns** (14.17 days) and peak **17,737,805 physical qubits** on the 19,248,768-qubit title machine, both equal to the compiler's figures. It is compiled with the 23 options of the gap study plus `distance-loops` and `call-ranges`, without which the VM cannot walk the inverse QFT (finding F81 of `docs/design/QEC_TO_SYS_PASSES.md`). Each Cuccaro `UMA` takes one `|AutoCCZ>` state in the `.qppm` (`S-ACCX-OPEN`, `docs/design/CCZ_SELECTION_PASS.md` §8.16). The listing (md5 `0e37795b`) is compiled by the recorded compiler and recipe with the decoder latency of the standard, 9.45 µs (the paper's 10 µs reaction time less the shared 550 ns readout).

The [gap report](Reports/GAP_AND_SENSITIVITY_2026_10_02.md#1-summary) describes the earlier 16.30-day listing (section-2 machine, admitted in actual-services mode); its figures are history. The VM's protocol rules that only count (audit S9) are reported in the verdict, not enforced; see the [current VM scope](../../../../ftq_vm/README.md). No Lean theorem establishes this listing's timing; `Semantic/Compilation/StochasticSuccess.lean` turns the `.qppm`'s location counts, with the idle locations of this listing's 14.17 days, into a success bound (Λ ≤ 12.0326, at least 5.88·10⁻⁶ per run).

How the runtime moves with each machine service is measured in the [sensitivity report](Reports/SENSITIVITY_2026_10_15.md): 77 machine points along the six axes of the ResourceVC sensitivity figure, 69 validated by the VM ([point folders](Sensitivity/README.md)).

The roughly 68× runtime ratio is not a demonstrated paper error. Compiler overhead, chosen machine parameters and unconstructed paper scheduling premises all contribute.

## A concrete optimization example

A lookup writes many output bits. The compiler originally staggered independent work unnecessarily. `adaptive-pitch` removed 0.917 s per lookup-addition; `independent-trips` overlapped two disjoint adder pieces and removed 0.381 s. Together with smaller changes, the recorded program fell from 23.94 to 16.30 days. This is why the audit tracks both paper gaps and our own limitations.

## All identified gaps

The IDs below follow [the detailed ledger](Reports/GAP_AND_SENSITIVITY_2026_10_02.md#4-gap-map). **Paper** means an unstated, inconsistent or omitted premise; **ours** means a source/compiler/model choice; **open** means attribution is not settled. The table summarizes the report's dated candidate; it does not claim every item remains unchanged in today's compiler.

### Time

| ID | Gap and reason | Attribution |
|---|---|---|
| T1 | Lookup uses half-distance cycles through double-access hallways, without a circuit establishing two concurrent merges on one row. | Paper |
| T2 | Unary-iteration nodes need computation, measurement and uncomputation; their complete reaction schedule is absent. Our recursive lowering also prevents overlap with children. | Paper + ours |
| T3 | Copying one selected table word into up to 2,048 targets has no separate timing term. Our multi-target implementation has real preparation, merge and decode work. | Paper + model |
| T4 | One reaction time per adder Toffoli assumes timely AutoCCZ supply and effectively free surrounding Cliffords. | Paper premise + compiler |
| T5 | A constant reaction time gives no decoder count, input bandwidth or queueing bound. | Paper; our service sizes are assumptions |
| T6 | Routing is allocated board area, but lacks a time/bandwidth term. Our member extraction can be routing-bound. | Paper + model |
| T7 | Moving between lookup and addition layouts is folded into “approximately 1 millisecond”; neither estimator nor our logical layout constructs the row moves. | Paper + ours |
| T8 | Measurement-based unlookup lacks a complete schedule and classical phase-fixup latency. Our parity-grid/power-product implementation is more expensive. | Paper + ours |
| T9 | Factory supply has only 3.6% nominal margin, with no explicit buffer/rejection schedule. | Paper |
| T10 | The paper omits QFT rotation cost. Our coherent readout also differs from its much smaller classically controlled construction. | Paper + source |
| T11 | Coset/runway preparation is called negligible; our explicit construction costs time and gates. | Paper + source |
| T12 | A global ceiling in the estimator gives 505,965 lookup-additions; explicit nested integer loops give 506,616. | Paper arithmetic convention |
| T13 | Our routed extraction round lasts 1,175 ns rather than the paper's 1,000 ns. | Machine/lowering choice |
| T14 | Route latency, service bandwidths, decoder count and frame-update cost are supplied by us, not recovered from the paper. | Machine assumptions |
| T15 | Independent fanout work was unnecessarily staggered. Removed in the recorded candidate by `adaptive-pitch`. | Compiler; fixed for that candidate |
| T16 | Requesting magic states inside the consuming step exposes factory latency on the critical path. | Compiler |
| T17 | A recursive node cannot overlap its children in the recorded lowering. | Compiler |
| T18 | Worst-case guards and maximum loop trips reserve work that a concrete execution may not use. | Conservative compiler bounds |
| T19 | Independent runway pieces were serialized. Removed where capacity permits by `independent-trips`. | Compiler; fixed for that candidate |
| T20 | Frame updates over lookup targets remain serial in the recorded listing. | Compiler |

### Space

| ID | Gap and reason | Attribution |
|---|---|---|
| Q1 | The rounded 20 M estimate, 19.25 M script result and 22.3 M section-2 board use different layouts; routing rows differ between text and script. | Paper, partly disclosed |
| Q2 | The bounding-box layout does not place exponent qubits or T factories. | Paper |
| Q3 | The compact logical-qubit formula undercounts the paper's own padding. | Paper |
| Q4 | Our full exponent register is retained; the paper recycles a much smaller register. | Source |
| Q5 | Compiler qubit contracts were loose placeholders. The report's later VM run supplies the 16.10 M peak; the older “unknown” table entry is superseded. | Verification boundary |
| Q6 | Factories available and factories concurrently used are different. Extra supply does not speed a schedule that cannot consume it. | Compiler utilization |

### Error and success

| ID | Gap and reason | Attribution |
|---|---|---|
| E1 | Applying the paper's idle-error law to the 14.17-day attempt gives Λ = 11.62 expected idle faults at distance 27 (`Semantic/Compilation/StochasticSuccess.lean`). Increasing distance requires recompiling. | Paper law applied to our slower schedule |
| E2 | The paper's chosen distance has little slack when cycle or reaction time worsens; this limitation is disclosed. | Paper sensitivity |
| E3 | The paper imports a >99% recovery premise. Our recoverability theorem is conditional and the printed-artifact result is not numerically instantiated at the resource inputs. | Proof/input alignment |
| E4 | Text and script use different Ekerå–Håstad instance conventions. Our offset-reduction proof resolves the corresponding source obligation. | Paper convention; source repair |
| E5 | Text and script use different approximation-error formulas and numerical budgets. | Paper |
| E6 | Distillation-error figures differ between text and estimator at the stated distances. | Paper |
| E7 | The report's old exponential printed-noise criticism is superseded: current [printed-spec proof](../Semantic/Compilation/PrintedSpec.lean) uses the located linear term below. Tying its counts/rates to a full physical run remains necessary. | Updated proof boundary |
| E8 | The resource execution inputs and certified semantic witness have different bases, layouts and recovery parameters. | Our input alignment |
| E9 | The recorded resource bound is per attempt; it includes no retry distribution. | Our model |

For current logical artifacts, the proved probability bound has the form

```math
P(\mathrm{recoverable})\ge 1-\mathrm{ehTail}-2^{-B}-E-L,
\qquad L=p_LN_L+p_TN_T+p_IN_I.
```

Here $`E`$ is synthesis error, and $`L`$ depends on hypothesized located error rates and counts. It does not by itself give a physical success probability at the resource point.

### Checking and machine boundaries

| ID | Remaining obligation and why it matters |
|---|---|
| U1 | Replay mode and exact VM version matter. Default contract mode and actual-services mode are not interchangeable; a compiler-checked sweep point is not VM-admitted. |
| U2 | The recorded candidate has mostly placeholder gadget budgets. Tight generated contracts and a default-mode replay are separate deliverables. |
| U3 | Routing within one patch versus between patches changes the timing. The report's 13.60-day local-round variant is compiler-checked only. |
| U4 | Background maintenance is a reservation rather than an explicit syndrome schedule. It must be included when checking every capacity. |
| U5 | Flat routing omits distance and congestion. |
| U6 | Factory requests succeed deterministically in the model; stochastic failures and retries are absent. |
| U7 | The physical timing chain is not linked end to end by Lean, and historical working-tree changes affect reproduction. |
| U8 | Older printed QPPM resource summaries are not exact Toffoli counts; use the source-bound count with its stated scope. |

The report also derives [necessary service rates](Reports/GAP_AND_SENSITIVITY_2026_10_02.md#64-what-the-papers-own-design-demands-from-the-system), a [finite-syndrome-bandwidth floor](Reports/GAP_AND_SENSITIVITY_2026_10_02.md#65-a-sound-floor-what-a-finite-syndrome-link-does-to-the-papers-own-estimate) and [classical-memory requirements](Reports/GAP_AND_SENSITIVITY_2026_10_02.md#66-classical-memory). These analyses have their own assumptions; they do not rely on claiming our schedule is optimal.

## Reproduce and inspect

[Saved machine, contracts and execution inputs](Inputs/RuntimeGap) · [Sensitivity report](Reports/SENSITIVITY_2026_10_15.md) · [VM admission record](Reports/VM_ADMISSION_RESULTS_2026_10_05.md) · [Exact historical recipe](Reports/GAP_AND_SENSITIVITY_2026_10_02.md#9-reproducing)

From the repository root, after building the compiler:

```powershell
python3 scripts/regenerate_paper_listings.py --papers GE2021 --out compiler/_scratch/readme-ge2021-20261007
```

This compiles the listing of record again (about 25 minutes, 9 GB); its md5 is the one the paper point records. A VM verdict is a separate run (the command is in the paper point's `vm.json` provenance). The earlier 16.30-day recipe depends on its recorded compiler snapshot.

| Supporting material | Scope |
|---|---|
| [Logical gadget counts](Logical/Gadgets/README.md), [runways](Logical/Runway/README.md), [readout](Logical/Readout/README.md), [summary](Logical/Summary/README.md) | Source-bound proof indexes |
| [Earlier input catalog](../../Resource/PaperInputs/GE2021/README.md) | Component tests and earlier compilation barriers |
| [Workspace reuse](Reports/WORKSPACE_REUSE.md), [exponent boundaries](Reports/EXPONENT_BOUNDARIES.md) | Historical repairs and their evidence |
| [Faithfulness ledger](Reports/FAITHFULNESS_LEDGER.md) | Detailed reconstruction choices |
