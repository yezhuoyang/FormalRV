# Cain–Xu 2026

**Can high-rate error-correcting codes turn parallel arithmetic into the paper's physical resource estimate?** This audit follows the [paper](https://arxiv.org/abs/2603.28627) from a full Shor program to explicit LP24 code operations and a timed listing.

[Resource findings and all gaps](Resource/README.md) · [Semantic proofs](Semantic/README.md) · [All three audits](../README.md)

## Selected paper target

| Paper point | Benchmark | Paper estimate |
|---|---|---|
| Small machine | ECC-256 | About 10,000 atoms; the title's scale |
| Small machine | RSA-2048 | 11,033 atoms, about 118 years |
| Time-efficient machine | RSA-2048 | About 102,000 atoms, 97 days |

The full program here targets the **time-efficient RSA point**. LP24 is an explicit stand-in for its rate-based code premise. It is not a completed implementation of the small LP24/BB18 machine or the ECC workload.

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

**The current program compiles to a timed listing; the VM stops on it without a verdict, and the listing is not installed in this folder.** On 2026-10-11 the program's lookup was replaced by a decoded lookup: the address is copied by CNOT trees, decoded into one flag per table entry by `w` levels of parallel Toffolis, each entry is written by one fan-out, and the flags are uncomputed by measurement. This is the direction of the logarithmic-depth lookup the paper cites; the paper counts none of its extra qubits. The source, the logical-measurement stage and the LP24 stage in this folder are that program, and it is the only Cain–Xu program in the repository.

The compiled listing and the runtime figures that stood here before (milestones M1–M8, 571,649.725 days at M6) belonged to the earlier unary-lookup program and were removed with it. The installed stages compiled for the first time on 2026-10-12: 7,453,581 listing lines in 13 minutes, the compiler's checks passed with the open items its report lists. The compiler itself does not evaluate the program's end at the paper point, and the resource VM, which gives the runtime and the peak qubit count, returns no verdict on this listing: after 2 h 26 min it stopped at the loop over the 606 multiplications of the modular exponentiation, a loop shape its walk does not handle yet (the two work registers alternate from one multiplication to the next, and the exponent register crosses two code-block boundaries). It refused no resource rule on the way. Until the VM returns a verdict there is no runtime and no peak-qubit count for Cain–Xu. [The compile, its report and where the VM stops](Resource/System/README.md)

The semantic proof covers every source row of the program, the decoded lookup's included; the top theorems take no hypothesis about a source row. [Semantic guide](Semantic/README.md)

The paper also leaves timing, space and error-budget premises unconstructed or uncharged. The [gap guide](Resource/README.md) separates them from our own lowering and scheduling. Earlier one-lookup kernel figures were withdrawn and must not be extrapolated to the full paper.

## Explore or reproduce

Start with the [source](CainXu2026.prog) and its [semantic guide](Semantic/README.md). After building the compiler, a fresh candidate can be generated from the repository root:

```powershell
python scripts/regenerate_paper_listings.py --papers CainXu2026 --out compiler/_scratch/readme-cainxu-20261007
```

On the 32 GB development machine this compile needs the compiler's heap budget (`FORMALRV_HEAP_BUDGET_MB=8500` in the environment); it then takes 13 minutes and 10 GB. The [provenance guide](Resource/System/Full/README.md) lists the inputs and the command of each stage.
