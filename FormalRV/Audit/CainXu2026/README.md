# Cain–Xu 2026

**Can high-rate error-correcting codes turn parallel arithmetic into the paper's physical resource estimate?** This audit follows the [paper](https://arxiv.org/abs/2603.28627) from a full Shor program to explicit LP24 code operations and a timed listing.

[Resource findings and all gaps](Resource/README.md) · [Semantic proofs](Semantic/README.md) · [All three audits](../README.md)

## Which claim are we auditing?

| Paper point | Benchmark | Paper estimate |
|---|---|---|
| Small machine | ECC-256 | About 10,000 atoms; the title's scale |
| Small machine | RSA-2048 | 11,033 atoms, about 118 years |
| Time-efficient machine | RSA-2048 | About 102,000 atoms, 97 days |

The full program here targets the **time-efficient RSA point**. LP24 is an explicit stand-in for its rate-based code premise. It is not a completed implementation of the small LP24/BB18 machine or the ECC workload. [Architecture evidence](Resource/Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md#3-the-papers-claims)

## The key question: where does parallelism come from?

A carry-lookahead adder combines short carry summaries in a tree:

```text
bits:       0 1 2 3 4 5 6 7
pairs:       +   +   +   +
groups:        +       +
whole word:        +
```

The logarithmic number of logical layers helps only if the machine can perform the layer's measurements concurrently. Several logical qubits share one high-rate code block. Independent gates on those logical qubits therefore need a concrete joint surgery construction, its ancillas and its schedule. This interface is a central open audit question.

## Read the result with its scope

The **M6 milestone of 2026-10-07** compiles the whole program and has a declared bound of **571,649.725 days** on its recorded permissive machine. The listing passed the compiler's mandatory checks; 43 allocation separations remain unproved in a report-only check. **There is no full independent VM replay for this milestone.** [Logs, inputs and explanation](Resource/System/README.md)

Much of the discrepancy belongs to our lowering and scheduling. The paper also leaves timing, space and error-budget premises unconstructed or uncharged. The [gap guide](Resource/README.md) separates them. Earlier one-lookup kernel figures were withdrawn and must not be extrapolated to the full paper.

## Explore or reproduce

Start with the [source](CainXu2026.prog) and its [semantic guide](Semantic/README.md). After building the compiler, a fresh candidate can be generated from the repository root:

```powershell
python scripts/regenerate_paper_listings.py --papers CainXu2026 --out compiler/_scratch/readme-cainxu-20261007
```

This can take hours and substantial memory. Current factory inputs and options have changed since M6, so this produces a new candidate, not an exact M6 replay. The [provenance guide](Resource/System/Full/README.md) separates historical commands from current generation.
