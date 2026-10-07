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

## Program specification and Hoare proof

The [primer's swap gadget](FormalRV/Examples/Primer/primer.prog) exchanges two
qubits with three controlled-X gates. This is actual `.prog` syntax; Python
highlighting is used for the custom language's examples below.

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

`requires` constrains addresses; `assumes` and `ensures` specify states.
`resource` declares obligations: logical gate counts are not physical-qubit or
runtime estimates. Here `width` means gates in a layer, not qubits.

**1. Apply the gate axiom.** Fix bits $`u,v\in\{0,1\}`$ and legal, distinct
addresses $`a,b`$. Each assertion below states the full two-qubit state.
For any bits $`x,y`$, controlled-X flips its target by the control bit:

```math
\begin{gathered}
\frac{}{
  \{|x\rangle_a\otimes|y\rangle_b\}\;
  \mathrm{CX}(a,b)\;
  \{|x\rangle_a\otimes|x\oplus y\rangle_b\}
}\;\text{(CX)}
\\
\frac{}{
  \{|x\rangle_a\otimes|y\rangle_b\}\;
  \mathrm{CX}(b,a)\;
  \{|x\oplus y\rangle_a\otimes|y\rangle_b\}
}\;\text{(CX)}
\end{gathered}
```

**2. Derive the assertion after each command.** The consequence rule lets us
replace a postcondition by an equivalent one. Use $`x\oplus x=0`$, associativity
and commutativity:

```math
\begin{array}{ll}
\{|u\rangle_a\otimes|v\rangle_b\} & \text{precondition}\\
\quad\mathrm{CX}(a,b) & \text{CX rule}\\
\{|u\rangle_a\otimes|u\oplus v\rangle_b\} & \text{after the first gate}\\
\quad\mathrm{CX}(b,a) & \text{CX rule}\\
\{|u\oplus(u\oplus v)\rangle_a\otimes|u\oplus v\rangle_b\} & \text{raw postcondition}\\
\{|v\rangle_a\otimes|u\oplus v\rangle_b\} & \text{consequence}\\
\quad\mathrm{CX}(a,b) & \text{CX rule}\\
\{|v\rangle_a\otimes|v\oplus(u\oplus v)\rangle_b\} & \text{raw postcondition}\\
\{|v\rangle_a\otimes|u\rangle_b\} & \text{consequence: required postcondition}
\end{array}
```

**3. Compose the triples.** First join the first two gates by the sequence rule:

```math
\frac{
  \begin{gathered}
    \{|u\rangle_a\otimes|v\rangle_b\}\;
    \mathrm{CX}(a,b)\;
    \{|u\rangle_a\otimes|u\oplus v\rangle_b\}
    \\
    \{|u\rangle_a\otimes|u\oplus v\rangle_b\}\;
    \mathrm{CX}(b,a)\;
    \{|v\rangle_a\otimes|u\oplus v\rangle_b\}
  \end{gathered}
}{
  \{|u\rangle_a\otimes|v\rangle_b\}\;
  \mathrm{CX}(a,b);\mathrm{CX}(b,a)\;
  \{|v\rangle_a\otimes|u\oplus v\rangle_b\}
}\;\text{(Seq)}
```

Then append the third gate to obtain the complete swap specification:

```math
\frac{
  \begin{gathered}
    \{|u\rangle_a\otimes|v\rangle_b\}\;
    \mathrm{CX}(a,b);\mathrm{CX}(b,a)\;
    \{|v\rangle_a\otimes|u\oplus v\rangle_b\}
    \\
    \{|v\rangle_a\otimes|u\oplus v\rangle_b\}\;
    \mathrm{CX}(a,b)\;
    \{|v\rangle_a\otimes|u\rangle_b\}
  \end{gathered}
}{
  \{|u\rangle_a\otimes|v\rangle_b\}\;
  \mathrm{CX}(a,b);\mathrm{CX}(b,a);\mathrm{CX}(a,b)\;
  \{|v\rangle_a\otimes|u\rangle_b\}
}\;\text{(Seq)}
```

Each gate leaves the other wires unchanged. The [source-bound proof](FormalRV/Examples/Primer/Proof.lean)
checks this basis-state specification. The exact, phase-preserving CX action also
extends the swap identity linearly to superpositions; basis probabilities alone
would not justify that step.

**4. Add the costs.** Three CX gates contribute $`1+1+1=3`$ Clifford gates and
zero Toffoli, T, rotation or measurement gates. The linked
[resource proof](FormalRV/Examples/Primer/Resource.lean) checks these five counts;
it does not certify the displayed `depth`, `width` or `ops` fields.

## `.qppm` example and proof

A `.qppm` program exposes Pauli-product measurements and outcome-dependent corrections.
The primer's [actual measurement/reset gadget](FormalRV/Examples/Primer/primer.qppm)
measures Z and corrects the qubit when the recorded result is 1:

```python
gadget mz(q0, cb):
  measure Z q[q0] -> c[cb]
  when c[cb]:
    frame X q[q0]
```

Take `q0 = 0`, `cb = 1`, and `dim = 3`, with a clean record and a distinct clean
measurement helper. We prove the **ideal, noiseless behavior** on the concrete
input $`(|0\rangle_{q[0]}+|1\rangle_{q[0]})/\sqrt{2}`$.

**1. Apply the measurement rule.** Result 0 selects the +1 eigenspace of Z;
result 1 selects the −1 eigenspace:

```math
\begin{aligned}
\frac{I+Z}{2}\,
\frac{|0\rangle+|1\rangle}{\sqrt{2}}
&=\frac{|0\rangle}{\sqrt{2}}
\\
\frac{I-Z}{2}\,
\frac{|0\rangle+|1\rangle}{\sqrt{2}}
&=\frac{|1\rangle}{\sqrt{2}}.
\end{aligned}
```

Each branch has probability $`1/2`$, the squared norm of its unnormalized state.
After normalization, the recorded branches are
$`c[1]=0\land|0\rangle_{q[0]}`$ and $`c[1]=1\land|1\rangle_{q[0]}`$.

**2. Prove both correction branches.** `when c[1]` skips the correction for 0
and tracks an X correction for 1. Since $`X|1\rangle=|0\rangle`$ in the logical
state, the conditional rule gives the following derivation. Here $`\lor`$
denotes the recorded classical alternatives; the conclusion holds for their
probabilistic mixture.

```math
\frac{
  \begin{gathered}
    \{c[1]=0\land|0\rangle_{q[0]}\}\;
    \mathrm{skip}\;\{|0\rangle_{q[0]}\}
    \\
    \{c[1]=1\land|1\rangle_{q[0]}\}\;
    \mathrm{frame}\ X\ q[0]\;\{|0\rangle_{q[0]}\}
  \end{gathered}
}{
  \begin{gathered}
    \{(c[1]=0\land|0\rangle_{q[0]})
       \lor(c[1]=1\land|1\rangle_{q[0]})\}
    \\
    \mathrm{when}\ c[1]:\ \mathrm{frame}\ X\ q[0]
    \\
    \{|0\rangle_{q[0]}\}
  \end{gathered}
}\;\text{(If)}
```

**3. Compose measurement and correction.** The sequence rule yields the reset
specification:

```math
\left\{\frac{|0\rangle_{q[0]}+|1\rangle_{q[0]}}{\sqrt{2}}\right\}
\;\mathrm{mz}(0,1)\;
\{|0\rangle_{q[0]}\}.
```

The qubit finishes at zero in both branches; the record keeps the result, with
$`\Pr[c[1]=0]=\Pr[c[1]=1]=1/2`$. The saved logical budget declares one measurement,
at most one frame correction, no T-state preparation and zero synthesis error.
Physical readout, decoder latency and helper storage become explicit later.

The [reset proof](FormalRV/Examples/Primer/MzPPMSpecSat.lean) and
[channel proof](FormalRV/Examples/Primer/MzArtifactChannel.lean) are tied to the
parsed gadget. The full printed specification additionally contains noise and
outcome-error bounds; the ideal calculation above does not discharge those
extra obligations. Recheck the existing proofs from the repository root:

```sh
lake build FormalRV.Examples.Primer.MzPPMSpecSat FormalRV.Examples.Primer.MzArtifactChannel
```

## Compilation pipeline

Each layer exposes a new decision: logical operations, error-correcting codes,
then physical timing. Named gadgets and loops remain compact, even for RSA-sized
programs.

**One X gate through all four layers.** These excerpts follow the existing
[Pauli example](FormalRV/Examples/Pauli/Pauli.prog), specialized to one logical
qubit and a distance-three surface code. Declarations are omitted here; the
[complete reproduction commands](compiler/README.md#compile-a-small-example)
include the machine and resource contract.

**1. `.prog` — the algorithm.** Flip logical qubit 0.

```python
program[q: n]:
  X(0)
```

**2. `.qppm` — logical operations.** Represent X as a Pauli-frame update; this
operation needs no magic state or measurement.

```python
program[q: n, c: 0]:
  frame X q[0]
```

**3. `.qec` — encoded operations.** Select the logical X of a Surface
$`[[9,1,3]]`$ block: nine physical data qubits encode one logical qubit.

```python
frame X[LogicData[0][0]]
```

**4. `.sysprog` — physical resources and time.** The chosen code represents
logical X on physical positions 0, 3 and 6. The syscall records a pending Pauli
correction, rather than executing three X gates. The machine assigns it 100 ns:

```python
@0 ns  pauli_frame_update X data[0], X data[3], X data[6]
```

The complete tiny run uses **9 physical qubits and 100 ns** under that test
machine. The encoded block is assumed resident; this example only updates a
frame, without preparing the block or performing a syndrome extraction cycle.
More involved operations introduce preparation, gates,
measurements and decoding.

**Optimization passes.** A pass can recognize a gate identity before choosing
its encoded implementation:

```math
H_t\,\mathrm{CX}_{c,t}\,H_t=\mathrm{CZ}_{c,t}.
```

For example, `fuse-hcxh` emits a surgery CZ for this pattern. Other passes retain
CCZ-state injections or overlap decoding with arriving syndrome measurements.
These choices express paper optimizations; their costs still depend on factory,
code, bandwidth and timing assumptions.

Lean rulebooks establish local semantic transformations, with checks linking
selected emitted artifacts to those rules. Coverage depends on the artifact and
passes; complete correctness of the system compiler remains open. See the
[compiler design and proof boundaries](compiler/README.md).

## Fault-tolerant virtual machine design

The VM reads `.sysprog` and the machine independently, then reconstructs two
ledgers: **which qubits are live**, and **which services are occupied over time**.
It recomputes completion and peak demand rather than accepting the compiler's totals.

For example, with a 1,000 ns preparation latency and a 100 ns gate latency:

```python
@0 ns     request_ancilla count=3 ancilla[0:2]
@1000 ns  H ancilla[0]
@1100 ns  release_ancilla count=3 ancilla[0:2]
```

The inclusive range contains three qubits. Preparation reserves **3 qubits/µs**;
storage stays live until release. The detailed VM rejects moving H to 999 ns
because its operand is not ready. [Run this complete example](FormalRV/Examples/SystemAudit/prepare_release.sysprog).

Gate, routing, factory, decoder and bandwidth reservations add when their time
windows overlap. Calls also reserve private memory. Every demand must fit the
declared supply; see the [syscall examples and resource rules](ftq_vm/README.md).

Small Lean certificates prove selected modeled resource properties. The separate
symbolic VM handles large loops without enumerating each trip. **Its verdict is
conditional on its model and implementation:** the whole VM is not proved sound
in Lean, and the native engine does not establish quantum correctness or full
routing/classical causality. Factory contracts and physical error models remain
explicit assumptions.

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

## Run a small example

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
