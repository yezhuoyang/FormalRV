# Cain–Xu 2026

**Can high-rate error-correcting codes turn parallel arithmetic into the paper's physical resource estimate?** This audit follows the [paper](https://arxiv.org/abs/2603.28627) from a full Shor program to explicit LP24 code operations and a timed listing.

[Resource findings and all gaps](Resource/README.md) · [Semantic proofs](Semantic/README.md) · [All three audits](../README.md)

## Selected paper target

| Paper point | Benchmark | Paper estimate |
|---|---|---|
| Small machine | ECC-256 | About 10,000 atoms; the title's scale |
| Small machine | RSA-2048 | 11,033 atoms, about 118 years |
| Time-efficient machine | RSA-2048 | About 102,000 atoms, 97 days |

The full program here targets the **time-efficient RSA point**. LP24 is an explicit stand-in for its rate-based code premise. It is not a completed implementation of the small LP24/BB18 machine or the ECC workload. [Architecture evidence](Resource/Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md#3-the-papers-claims)

## Parallelism and resource assumptions

A carry-lookahead adder combines short carry summaries in a tree:

```text
bits:       0 1 2 3 4 5 6 7
pairs:       +   +   +   +
groups:        +       +
whole word:        +
```

The logarithmic number of logical layers helps only if the machine can perform the layer's measurements concurrently. Several logical qubits share one high-rate code block. Independent gates on those logical qubits therefore need a concrete joint surgery construction, its ancillas and its schedule. This interface is a central open audit question.

## Read the result with its scope

**No timed listing of the current program exists.** On 2026-10-11 the program's lookup was replaced by a decoded lookup: the address is copied by CNOT trees, decoded into one flag per table entry by `w` levels of parallel Toffolis, each entry is written by one fan-out, and the flags are uncomputed by measurement. This is the direction of the logarithmic-depth lookup the paper cites; the paper counts none of its extra qubits. The source, the logical-measurement stage and the LP24 stage in this folder are that program, and it is the only Cain–Xu program in the repository.

The compiled listing and the runtime figures that stood here before (milestones M1–M8, 571,649.725 days at M6) belonged to the earlier unary-lookup program and were removed with it. The first staged compile of the current program was stopped by the shared machine's memory guard before the scheduler finished. Until a compile completes there is no runtime, no peak-qubit count and no VM verdict for Cain–Xu. [What ran and where it stopped](Resource/System/README.md)

The semantic proof is complete except for one source row, the lookup-add step over the decoded lookup, which the top theorems carry as an explicit hypothesis. [Semantic guide](Semantic/README.md)

The paper also leaves timing, space and error-budget premises unconstructed or uncharged. The [gap guide](Resource/README.md) separates them from our own lowering and scheduling. Earlier one-lookup kernel figures were withdrawn and must not be extrapolated to the full paper.

## Explore or reproduce

Start with the [source](CainXu2026.prog) and its [semantic guide](Semantic/README.md). After building the compiler, a fresh candidate can be generated from the repository root:

```powershell
python scripts/regenerate_paper_listings.py --papers CainXu2026 --out compiler/_scratch/readme-cainxu-20261007
```

On 2026-10-11 this compile did not finish within the memory left on the 32 GB development machine. The [provenance guide](Resource/System/Full/README.md) lists the inputs and the command of each stage.
