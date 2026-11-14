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

## What is in this folder

One program, in four stages: the whole Shor program for the time-efficient RSA point, with the decoded lookup
(owner decision 2026-10-11) and one address zone shared by every lookup window (owner decision 2026-10-12).
On 2 November 2026 the owner approved sizing that zone to its use (CX26 F22): `prepare_qec --opt zone-to-use --point`
reserves one window's zone, 84 logical qubits, instead of 418 windows' 35,112, and moves the registers above it down; the
stored stages keep the reservation, and the pass produces the sized variant. The one-basis machine model of the same
feature is a machine input, [`Resource/System/Closure_one_basis/`](Resource/System/Closure_one_basis/README.md).
Each stage is a folder; read its joined text through `scripts/program_sources.py`, never one member alone.

| Stage | What it is | md5 of the joined text (LF) |
|---|---|---|
| [`CainXu2026.prog/`](CainXu2026.prog) | the source, 63 gadgets: two coset preparations, the Hadamards, the modular exponentiation (606 multiplications of 418 lookup-additions each pass), the inverse Fourier transform, the measurements | `775fc8d0642ff23aca6e11cddb955074` |
| [`CainXu2026.qppm/`](CainXu2026.qppm) | its compilation to logical Pauli product measurements | `fe4056ef881c3e63d5d2e3d7c235ca2d` |
| [`CainXu2026.qec/`](CainXu2026.qec) | its lowering to LP24 code blocks, 73 gadgets | `e98613270e3ccba258ae2e9b57f0d62b` |
| [`CainXu2026.sysprog/`](CainXu2026.sysprog) | the timed listing of the whole program on the machine of the seven-audit standard at the paper point, 722 MB, stored with Git LFS | `a9731c027573a4318c53add9d0e317c4` |

## Results

**The listing is validated by the resource VM at the paper point: a runtime bound of 4,474 years on
400,371 qubits.** That is the runtime of this serial LP24 schedule, an upper bound. The paper's 97 days on
about 102,000 atoms assume parallel logical arithmetic (parallel Pauli product measurements on its high-rate
blocks) that no construction in this repository implements for LP24; [the gap guide](Resource/README.md)
decomposes the ratio.

| Result | Value | Evidence |
|---|---|---|
| Source semantics | every source row proved; the end-to-end theorems take no hypothesis about a source row | [Semantic guide](Semantic/README.md) |
| System runtime bound (VM, paper point) | 141,174,472,738,582,350,950 ns, 4,474 years | [System guide](Resource/System/README.md), receipts in [`Resource/System/Pieces/`](Resource/System/Pieces) |
| Peak qubits (VM) | 400,371 | same |
| Largest service use (VM) | 147,837 concurrent gates, 58 decoders, 1 factory at a time (the machine declares 1,160) | same |
| Against the paper's 97 days | ×16,845 | [the runtime against the paper's](Resource/README.md#the-runtime-against-the-papers) |
| Layer runtimes (longest paths of `.prog`, `.qppm`, `.qec`) | 21.81, 558.08 and 43,925.7 days | [Runtime guide](Resource/Runtime/README.md) |
| Machine-parameter sensitivity | 93 settings, one input at a time: 76 validated by the VM, 16 refused by the compiler, 1 refused by the VM (the compiler bug F84, fixed in `b18dd39a`) | [the study](Resource/Reports/Sensitivity_2026_10_22/README.md) |

The paper also leaves timing, space and error-budget premises unconstructed or uncharged; [the gap
guide](Resource/README.md) separates them from our own lowering and scheduling.

## Reproduce

From a clone, at the repository root. The listing is in Git LFS:

```bash
git lfs install && git lfs pull --include "FormalRV/Audit/CainXu2026/CainXu2026.sysprog/**"
```

Build the tools (OCaml 5.3 with zarith, and Lean's `lake`):

```bash
lake build nexpr_canon
dune build --root compiler bin/main.exe bin/prepare_qec.exe bin/qec_sys_staged.exe
dune build --root ftq_vm/ocaml ./resource_vm.exe
```

Then run [`Resource/Tools/Reproduce/reproduce.sh`](Resource/Tools/Reproduce/reproduce.sh) with an output
directory and a step; every step compares what it makes with the installed stage and stops at a difference:

| Step | What it does | Cost on the 32 GB development machine |
|---|---|---|
| `stages` | `.prog` → `.qppm` (`progc`) → `.qec` (`prepare_qec`, LP24) | about a minute |
| `listing` | `.qec` → `.sysprog` with `scripts/regenerate_paper_listings.py` (the staged compiler, the committed machine, contracts and paper point in [`Resource/System/Full/`](Resource/System/Full/README.md)) | 15 minutes, about 11 GB |
| `vm` | the resource VM on the installed listing at the paper point, by the program's 18 pieces | about 2 hours in sequence, 4.5 GB a piece |

```bash
bash FormalRV/Audit/CainXu2026/Resource/Tools/Reproduce/reproduce.sh /tmp/cainxu all
```

The Lean proofs build with `lake build FormalRV.Targets.CainXu2026`. The machine-parameter study's scripts and
their inputs are in [`Resource/Tools/Sensitivity/`](Resource/Tools/Sensitivity/README.md).
