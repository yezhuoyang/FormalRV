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

**The program compiles to a timed listing that the resource VM validates at the paper point: 2,541 years on 400,371 qubits** (the listing the compiler of `7d81cf63` makes from the one-zone stages, judged by the program's 18 pieces on 2026-10-15; [the verdict](Resource/System/README.md#the-verdict-of-the-current-compiler-2026-10-15)). The VM's first verdict, on 2026-10-12, was a refusal, because the modular exponentiation is scheduled at 3,155 years and its contract allowed 127; the owner raised that limit and the program's, and on 2026-10-13 the whole listing was validated under them. On 2026-10-11 the program's lookup was replaced by a decoded lookup: the address is copied by CNOT trees, decoded into one flag per table entry by `w` levels of parallel Toffolis, each entry is written by one fan-out, and the flags are uncomputed by measurement. This is the direction of the logarithmic-depth lookup the paper cites; the paper counts none of its extra qubits. The source, the logical-measurement stage and the LP24 stage in this folder are that program, and it is the only Cain–Xu program in the repository.

The compiled listing and the runtime figures that stood here before (milestones M1–M8, 571,649.725 days at M6) belonged to the earlier unary-lookup program and were removed with it. The installed stages compiled for the first time on 2026-10-12: 7,453,581 listing lines in 13 minutes, the compiler's checks passed with the open items its report lists. The compiler itself does not evaluate the program's end at the paper point; the resource VM does. On 2026-10-12 it walked the preparation and all 606 multiplications of the modular exponentiation in 46 minutes and refused the listing at the exponentiation's own contract: `cxModExp` is bounded at 99,553,134,567,845,640,000 ns (1.15 million days) against a contract limit of 4·10^18 ns. That run is of the program with one address zone, which the owner chose the same day; its stages are on a branch until its Lean row is restated, and the stages in this folder still give every multiplier window a zone of its own. The inverse Fourier transform and the program's end were not reached in that run. At two reduced points whose runtime fits the contract (all 606 multiplications of 16 windows; 20 multiplications of all 418 windows; an 11-trip transform) the same listing is validated to the program's end, with a peak of 400,371 qubits and one factory in use at a time. On the evening of 2026-10-12 the owner had the two limits the paper point exceeds raised (the exponentiation's to 10^20 ns, the program's to 1.01·10^20 ns), and the audit goes by steps since: the part after the exponentiation, compiled as a program of its own, is validated at the paper point on a copy cut to 200 arms a ladder (11.1 years, peak 381,403 qubits; a scout), and on 2026-10-13 the whole program, compiled with two options that print the inverse transform by the distance between its wires, was walked on all arms: `RESOURCE_VALIDATED`, runtime bound 99,992,048,350,300,762,000 ns (1,157,315 days), peak 400,371 qubits, no contract inferred. The listing is reproduced byte for byte by the landed compiler; it and its one-zone stages are not installed in this folder yet. The current compiler's listing of the same stages gives 2,541 years, with the same Toffoli and CNOT steps. The figure is the runtime of this serial LP24 schedule, not the paper's 97 days. [The compile, the VM's verdict, the steps and what is owed](Resource/System/README.md)

The semantic proof covers every source row of the program, the decoded lookup's included; the top theorems take no hypothesis about a source row. [Semantic guide](Semantic/README.md)

The paper also leaves timing, space and error-budget premises unconstructed or uncharged. The [gap guide](Resource/README.md) separates them from our own lowering and scheduling. Earlier one-lookup kernel figures were withdrawn and must not be extrapolated to the full paper.

## Explore or reproduce

Start with the [source](CainXu2026.prog) and its [semantic guide](Semantic/README.md). After building the compiler, a fresh candidate can be generated from the repository root:

```powershell
python scripts/regenerate_paper_listings.py --papers CainXu2026 --out compiler/_scratch/readme-cainxu-20261007
```

On the 32 GB development machine this compile needs the compiler's heap budget (`FORMALRV_HEAP_BUDGET_MB=8500` in the environment); it then takes 13 minutes and 10 GB. The [provenance guide](Resource/System/Full/README.md) lists the inputs and the command of each stage.
