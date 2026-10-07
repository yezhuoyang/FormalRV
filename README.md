# FormalRV

**From a quantum algorithm to an auditable resource estimate.**

[![Lean 4](https://img.shields.io/badge/Lean-4.29.1-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

How many physical qubits—and how much time—does factoring RSA-2048 actually require?
FormalRV audits three published estimates by making their algorithms, specifications,
compilation choices and machine assumptions explicit. Lean checks mathematical claims;
an independent resource VM checks the generated schedule against the declared machine.

[Three paper audits](FormalRV/Audit/README.md) · [Compiler guide](compiler/README.md) ·
[VM and syscalls](ftq_vm/README.md) · [Worked examples](FormalRV/Examples/README.md)

```mermaid
flowchart LR
  P[".prog<br/>Algorithm + specification"] -->|"magic states & measurements"| M[".qppm<br/>Logical operations"]
  M -->|"codes & surgery"| Q[".qec<br/>Encoded operations"]
  Q -->|"placement & scheduling"| S[".sysprog<br/>Timed system calls"]
  S --> V["Independent VM<br/>Resource checks"]
  H["Explicit machine<br/>qubits, services, latencies"] --> S
  H --> V
```

## A specification you can read

This is the swap gadget from the [primer](FormalRV/Examples/Primer/primer.prog).
It exchanges two distinct qubits using three controlled-X gates. The block is actual
`.prog` syntax, displayed with Python highlighting for readability.

```python
gadget qubitSwap[q: max(a, b) + 1](a, b):
  CX(a, b)
  CX(b, a)
  CX(a, b)

spec qubitSwap:
  ∀ u < 2 . ∀ v < 2 .
    requires   a ≠ b  ∧  a < dim  ∧  b < dim
    assumes    {{ |u⟩_q[a] ⊗ |v⟩_q[b] }}
    ensures    {{ |v⟩_q[a] ⊗ |u⟩_q[b] }}
    outcomes   none
    resource   { toffoli: 0, t: 0, clifford: 3, rot: 0, meas: 0,
                 depth: 3, width: 1, ops: 3 }
```

`requires` makes the addresses legal; `assumes` and `ensures` describe the input and
output states. `resource` is an obligation to check, not evidence by itself.
Here, three Clifford gates are counted; this is not yet a physical-qubit or runtime estimate.
The declared layer width is one gate, not the number of qubits.

The proof is ordinary Hoare reasoning. Write $P_{u,v}$ for the two-qubit basis state
$|u\rangle_a\otimes|v\rangle_b$. A controlled-X maps $(u,v)$ to $(u,u\oplus v)$.
Apply that rule three times and compose:

$$
\frac{
\begin{gathered}
\{P_{u,v}\}\;CX(a,b)\;\{P_{u,u\oplus v}\}
\\[3pt]
\{P_{u,u\oplus v}\}\;CX(b,a)\;\{P_{v,u\oplus v}\}
\\[3pt]
\{P_{v,u\oplus v}\}\;CX(a,b)\;\{P_{v,u}\}
\end{gathered}
}{
\{P_{u,v}\}\;CX(a,b);CX(b,a);CX(a,b)\;\{P_{v,u}\}
}\;\text{sequence}
$$

The simplification uses $x\oplus x=0$. Each gate leaves other wires unchanged.
The unitary identity also extends linearly to superpositions; checking basis
*probabilities* alone would not establish that. The repository binds its
[semantic proof](FormalRV/Examples/Primer/Proof.lean) and
[gate-count proof](FormalRV/Examples/Primer/Resource.lean) to the parsed source specification.

## Why compile in small steps?

Each stage exposes a different cost. A logical Toffoli can use a magic-state
injection; the chosen code determines the encoded operations; a real machine must
supply the state, move qubits, extract syndromes and decode the result in time.

The compiler retains loops and named gadgets, so an RSA-sized program need not be
expanded into billions of individual instructions. Small transformation rules
make optimizations reviewable:

| Example | What the compiler can express | What must be checked |
|---|---|---|
| Toffoli → a CCZ-state injection | Preserve a multi-qubit operation instead of immediately decomposing it into T gates | The injection implements the same operation, including measurement corrections |
| Two independent operations → overlapping time windows | Use multiple gates or decoders when the machine has capacity | Dependencies, qubit ownership and the sum of simultaneous service demands |
| Repeated syndrome rounds → streamed decoding | Model decoder work overlapping incoming measurements | Input readiness, bandwidth and reaction-time assumptions |

The first two compiler stages have Lean rulebooks for semantic preservation and
checks linking particular emitted artifacts to those rules. Coverage depends on
the artifact and enabled passes. The system compiler has local correctness results,
but its complete end-to-end correctness remains open. The
[compiler guide](compiler/README.md) explains the transformations and current proof boundaries.

## What the VM checks

A system call carries work: a gate occupies qubits and a gate service; preparation
allocates qubits; a magic-state request reserves factory workspace; decoding consumes
time, decoder capacity and classical bandwidth. The VM reads the schedule and machine
itself, independently of the compiler's reported totals.

For example, two calls each reserving **2 private qubits for 2 μs**, started **1 μs apart**,
need **4 private slots** during their overlap—even if each allocates its physical
ancillas for only the first microsecond. The [call-memory example](FormalRV/Examples/CallMemory/README.md)
checks this distinction between physical occupancy and full-call reservations.

Resource admission checks modeled demand against supply. Small Lean certificates
prove corresponding resource properties for selected examples; the fast symbolic
VM handles large loops without enumerating every trip. **A VM verdict is conditional
on its model and implementation.** The native VM does not establish quantum
correctness or route-before-gate causality, and the entire VM is not proved sound in
Lean. Factory contracts and physical error models remain assumptions. See the
[syscall reference and trust boundary](ftq_vm/README.md).

## The three audits

Read each paper page for its assumptions, every identified gap, saved evidence and
reproduction commands. These are audits of our explicit implementations; a slower
compiled schedule is not a lower bound on what the authors could achieve.

| Paper | Published target | State of the repository evidence, 2026-10-07 |
|---|---|---|
| [Gidney–Ekerå 2021](FormalRV/Audit/GidneyEkera2021/README.md) | About 20 million qubits, 8 hours ([paper](https://arxiv.org/abs/1905.09749)) | Saved 16.30-day run is provisional after VM soundness findings; machine and scheduling gaps are itemized |
| [Gidney 2025](FormalRV/Audit/Gidney2025/README.md) | Below 1 million qubits, below a week ([paper](https://arxiv.org/abs/2505.15917)) | Paper-machine compilation is refused; the saved 57.17-day run uses 1.5 million qubits and remains provisional after compiler and VM findings |
| [Cain–Xu 2026](FormalRV/Audit/CainXu2026/README.md) | Selected RSA-2048 point: 102,000 qubits, 97 days ([paper](https://arxiv.org/abs/2603.28627)) | Newer compiler schedules improve the historical baseline; no full VM replay establishes a resource result |

Semantic coverage is separate: Gidney 2025 retains the paper's **Assumption 2**.
Synthesis error and declared logical-noise rates must be included when interpreting
success bounds. No row above is a completed, unconditional source-to-hardware proof.

## Try a small example first

Use Python 3.14 (used for the checks below) and the Lean version in [lean-toolchain](lean-toolchain). Fetch Git LFS data when
cloning—the large audit listings need it. Commands below run from the repository root;
the compiler uses OCaml, Dune ≥ 3 and Zarith (setup in its guide).

```sh
git lfs pull
lake exe cache get
lake build FormalRV.Examples.Primer.Proof FormalRV.Examples.Primer.Resource
python -m unittest ftq_vm.test_call_memory ftq_vm.test_ancilla_preparation
```

For a paper, build its target, for example
`lake build FormalRV.Targets.GidneyEkera2021`, then follow that paper's resource
instructions. `lake build FormalRV.Targets.All` checks the aggregate proof target;
the default `lake build` covers the core only. Saved reports identify historical
runs; a fresh build or replay is a separate check and may expose newer failures.

[Examples](FormalRV/Examples/README.md) explain what to run and what each result means.
[Design documents](docs/README.md) hold the details; the
[code map](docs/codemap/README.md) locates existing components before you extend them.

[MIT license](LICENSE). Built on [Mathlib](https://github.com/leanprover-community/mathlib4),
with Shor foundations ported from [SQIR](https://github.com/inQWIRE/SQIR).
