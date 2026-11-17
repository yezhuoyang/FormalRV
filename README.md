# FormalRV

**From a quantum algorithm to an auditable resource estimate.**

[![Lean 4](https://img.shields.io/badge/Lean-4.29.1-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

How many physical qubits—and how much time—does factoring RSA-2048 actually require?
FormalRV audits published estimates by making their algorithms, specifications,
compilation choices and machine assumptions explicit. Lean checks mathematical claims;
an independent resource VM checks the generated schedule against the declared machine.

[Paper audits](FormalRV/Audit/README.md) · [Compiler guide](compiler/README.md) ·
[VM and syscalls](ftq_vm/README.md) · [Worked examples](FormalRV/Examples/README.md) ·
[Conventions](docs/reference/CONVENTIONS.md)

```mermaid
flowchart LR
  P[".prog<br/>Algorithm + specification"] -->|"magic states & measurements"| M[".qppm<br/>Logical operations"]
  M -->|"codes & surgery"| Q[".qec<br/>Encoded operations"]
  Q -->|"placement & scheduling"| S[".sysprog<br/>Timed system calls"]
  S --> V["Independent VM<br/>Resource checks"]
  H["Explicit machine<br/>qubits, services, latencies"] --> S
  H --> V
```

## Repository layout

Every paper audit uses the same four languages, one semantics and Hoare logic per language, and the same
compiler and VM; a paper folder holds only that paper's programs, proofs and machine inputs.

| Path | What it holds |
|---|---|
| [`FormalRV/Core`](FormalRV/Core), `QFT`, `QPE` | Gates with unitary and density semantics; the SQIR-ported QFT and phase estimation |
| [`FormalRV/QParam`](FormalRV/QParam), [`QParamSpec`](FormalRV/QParamSpec) | `.prog`: syntax and elaboration; the specification language, its parser, the Hoare logic (`Hoare/`) and the basis-state rail (`Basis/`) |
| [`FormalRV/Arithmetic`](FormalRV/Arithmetic), [`Shor`](FormalRV/Shor) | Adders, multipliers and lookups with their `.prog` proofs (`Arithmetic/Corpus`); Shor's algorithm and its success bounds |
| [`FormalRV/Descent`](FormalRV/Descent) | `.prog` → `.qppm`: the compiler passes (`Passes/`) and their soundness |
| [`FormalRV/PPM`](FormalRV/PPM), `PauliRotation`, [`QParamPPM`](FormalRV/QParamPPM), [`QParamSpecPPM`](FormalRV/QParamSpecPPM) | `.qppm`: Pauli-product measurements, gate → rotation → measurement, the language and its specifications and certificates |
| [`FormalRV/QEC`](FormalRV/QEC), [`QParamQEC`](FormalRV/QParamQEC), `QParamSpecQEC` | Codes (surface, lifted-product), GF(2) algebra and lattice surgery; the `.qec` language and its resource line |
| [`FormalRV/Compile`](FormalRV/Compile) | `.qppm` → `.qec` (`Passes/`) and `.qec` → `.sysprog` (`SysPasses/`) soundness, and the translation-validation certificates |
| [`FormalRV/System`](FormalRV/System), `QParamSys`, [`QParamSpecSys`](FormalRV/QParamSpecSys) | `.sysprog`: the timed system-call language, its parser, machine model and resource certificates |
| `FormalRV/Resource`, `Contract`, `Framework`, `Verifier` | Resource counters per language, the obligation framework, paper claims and the `#verify_clean` proof gate |
| [`FormalRV/Audit`](FormalRV/Audit/README.md) | One folder per paper audit, plus the rules and inputs they share |
| [`FormalRV/Examples`](FormalRV/Examples/README.md) | Worked examples and regression fixtures |
| [`FormalRV/Targets`](FormalRV/Targets) | Build targets: one per paper, `Examples`, and `All` (what CI builds) |
| [`compiler/`](compiler/README.md) | The OCaml compiler `.prog` → `.qppm` → `.qec` → `.sysprog`, its tests and hand-run tools |
| [`ftq_vm/`](ftq_vm/README.md) | The independent resource VM (OCaml) and the machine-point tool |
| [`scripts/`](scripts/README.md) | Repository guards run by CI, code generators and the code map |
| [`docs/`](docs/README.md) | Design documents, reference, maintenance inventories and the code map |

Before adding code, ask the [code map](docs/codemap/README.md) where it belongs
(`python3 scripts/codemap/codemap.py where "<subject>"`) and follow the [conventions](docs/reference/CONVENTIONS.md).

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

A `.qppm` program makes magic-state use and approximation error explicit.
The [primer's rotation loop](FormalRV/Examples/Primer/primer.qppm) repeats a small
Z rotation. Here is its body with a **normalized-state specification**: unlike
the saved primer's unnormalized sum, `|+⟩` and the postcondition below have norm one.

```python
gadget rzLadder(n, q0, j):
  for 0 <= i < n:
    ppmrot(-pi/2^(j+1)) Z q[q0] with tSynth[j+1] magic states anc[0,synthAnc[j+1]) c[0,synthBits[j+1])

spec rzLadder:
  requires   q0 < dim  ∧  3 ≤ j
  assumes    {{ |+⟩_q[q0] }}
  ensures    {{ (1 / sqrt(2)) *
    (|0⟩_q[q0] + (ω(-n, 2^(j+1)) * |1⟩_q[q0])) }}
    within ||Tr_anc(.)||_1 <= (n·synthEps[j+1])
      + 2 * (pL * NL_rzLadder(n, q0, j)
           + pT * NT_rzLadder(n, q0, j) + pI * N_I)
  outcomes   none
  resource   { meas: 0, frame: 0, magicT: n·tSynth[j+1],
               synthEps: n·synthEps[j+1] }
```

Here $`\omega(a,b)=e^{2\pi i a/b}`$. The synthesis tables declare each rotation's
T-state budget, temporary storage and required error bound. `meas: 0` counts explicit
measurement commands at this layer; synthesis can still contain measurements.
The header counts their noise locations as
$`N_L=n\,\mathrm{synthBits}[j+1]`$ and $`N_T=n\,\mathrm{tSynth}[j+1]`$;
$`N_I=V`$ counts idle locations.

**1. Apply the rotation rule.** Take `n = 2`, `q0 = 0`, `j = 3`, on one data
qubit with the synthesis implementation's clean, disjoint workspace.
Temporary workspace is clean for each request and reset before reuse; discarded
records are not read by later requests.
`ppmrot(θ) Z` denotes $`e^{-i\theta Z}`$, so `ppmrot(-pi/16) Z` changes the
relative phase by $`-\pi/8`$. Up to an irrelevant common phase:

```math
 e^{i\pi Z/16}
 \frac{|0\rangle+e^{i\beta}|1\rangle}{\sqrt{2}}
 =e^{i\pi/16}
 \frac{|0\rangle+e^{i(\beta-\pi/8)}|1\rangle}{\sqrt{2}}.
```

**2. Compose two approximate Hoare triples.** Assume each chosen synthesis
implementation has a trace-norm error at most $`\epsilon=\mathrm{synthEps}[4]`$
on every normalized input, including any required reference wires. A subscript
$`\epsilon`$ on a postcondition means that the output density matrix is within
$`\epsilon`$ of the displayed ket's density matrix, after discarding temporary ancillas.
The sequence rule adds errors because quantum channels contract trace distance:

```math
\frac{
  \begin{gathered}
    \left\{\frac{|0\rangle_{q[0]}+|1\rangle_{q[0]}}{\sqrt{2}}\right\}
    \;\mathrm{ppmrot}(-\pi/16)\,Z\,q[0]\;
    \left\{\frac{|0\rangle_{q[0]}+e^{-i\pi/8}|1\rangle_{q[0]}}{\sqrt{2}}\right\}_{\epsilon}
    \\
    \left\{\frac{|0\rangle_{q[0]}+e^{-i\pi/8}|1\rangle_{q[0]}}{\sqrt{2}}\right\}
    \;\mathrm{ppmrot}(-\pi/16)\,Z\,q[0]\;
    \left\{\frac{|0\rangle_{q[0]}+e^{-i\pi/4}|1\rangle_{q[0]}}{\sqrt{2}}\right\}_{\epsilon}
  \end{gathered}
}{
  \left\{\frac{|0\rangle_{q[0]}+|1\rangle_{q[0]}}{\sqrt{2}}\right\}
  \;\mathrm{rzLadder}(2,0,3)\;
  \left\{\frac{|0\rangle_{q[0]}+e^{-i\pi/4}|1\rangle_{q[0]}}{\sqrt{2}}\right\}_{2\epsilon}
}\;\text{(Approx-Seq)}
```

**3. Add logical error.** Assume trace-preserving noise channels. The noise
contract bounds each logical, magic-state and idle location by $`2p_L`$, $`2p_T`$
and $`2p_I`$, respectively, in trace norm
on trace-one states. A hybrid argument replaces one noisy location at a time;
triangle inequality adds their bounds, without assuming independent faults.
For this two-rotation example:

```math
\begin{aligned}
\left\|\mathrm{Tr}_{\mathrm{anc}}(\widetilde\rho_{\mathrm{out}})
       -\frac{(|0\rangle+e^{-i\pi/4}|1\rangle)
               (\langle0|+e^{i\pi/4}\langle1|)}{2}\right\|_1
&\le E,
\\
E&=\underbrace{2\,\mathrm{synthEps}[4]}_{\text{approximation error}}
  +\underbrace{2(p_LN_L+p_TN_T+p_IN_I)}_{\text{logical error}}.
\end{aligned}
```

Here the target density matrix is the outer product of the explicit final ket
in step 2. The factor 2 comes from using trace norm; the conventional trace
distance is half that norm. Repeating step 2 for `n` iterations yields the
specification's $`n\,\mathrm{synthEps}[j+1]`$ term.

**Concrete budget.** As illustrative inputs, take `tSynth[4] = 10`,
`synthBits[4] = 20`, `synthEps[4] = 10⁻⁶`, and `N_I = 100`, with
$`p_L=10^{-7},\ p_T=10^{-8},\ p_I=10^{-9}`$. Then the declared T-state budget is 20,
$`N_L=40`$ and $`N_T=20`$, giving:

| Contribution | Trace-norm bound |
|---|---:|
| Approximation | $`2\times10^{-6}`$ |
| Logical noise | $`2(40\times10^{-7}+20\times10^{-8}+100\times10^{-9})=8.6\times10^{-6}`$ |
| **Total** | **$`1.06\times10^{-5}`$** |

These numbers illustrate the calculation; they are not certified synthesis-table
or machine values. The proof requires witnesses for the chosen synthesis bounds,
workspace discipline and noise contracts. The repository checks the
[ideal source rotation](FormalRV/Examples/Primer/Proof.lean) and provides the
[trace-norm noise-composition theorem](FormalRV/Descent/Passes/Noise/LocatedNoise.lean);
this example does not claim a completed noisy certificate for the saved ladder.
Recheck those existing components from the repository root:

```sh
lake build FormalRV.Examples.Primer.Proof FormalRV.Descent.Passes.Noise.LocatedNoise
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

## `.qec` example: parallel lattice surgery

The [checked QEC-language example](FormalRV/Examples/QECLanguage/merge_batch.qec)
batches two ZZ measurements on four separate Surface $`[[9,1,3]]`$ blocks.
`P[block][logical]` names a logical qubit inside a block. The complete file
supplies the code declarations; its program and resource row are:

```python
program[q: 4, c: 96, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[2][0]] Z[P[3][0]] with anc[0,10)
  extract T0[0][0] rounds=3 -> c[0,96)
  Z[P[0][0]] Z[P[1][0]] Z[P[2][0]] Z[P[3][0]] = split T0
  decode rounds=3 c[0,96)

resource { merges: 1, ppms: 2, ppmrank: 2, extracts: 1, decodes: 1, allocs: 1 }
```

**Joint measurement.** `mergeBatch` represents one batched seam containing two
independent products. Extraction collects three rounds of syndrome records;
`split` restores the named logical ports, and `decode` processes the records.
The intended ideal measurement of $`Z_0Z_1`$ and $`Z_2Z_3`$ has branch operator

```math
M_{b_0,b_1}
=\frac{I+(-1)^{b_0}Z_0Z_1}{2}
 \frac{I+(-1)^{b_1}Z_2Z_3}{2},
\qquad b_0,b_1\in\{0,1\}.
```

The factors commute because they act on disjoint blocks. This is the logical
opportunity for parallel surgery; a physical implementation must also provide
disjoint helpers and avoid conflicting gates.

**Resource derivation.** There is one `mergeBatch` statement, two products and
two independent parities, giving `merges = 1`, `ppms = 2`, `ppmrank = 2`.
The [source-bound proof](FormalRV/Examples/QECLanguage/Proof.lean) checks exactly
those facts. `extracts: 1` counts an extraction statement, not one physical round.
The four blocks contribute $`4\times9=36`$ data qubits; the ten scratch identities
and 96 record cells are declared address space, not a complete hardware budget.

After physical lowering, suppose the two regions start together, use separate
helpers and satisfy all readiness dependencies. Let $`T_0,T_1`$ include final
decoding and cleanup, $`a_0,a_1`$ cover all additional physical storage, and
$`r_{0j},r_{1j}`$ bound the complete service demand of each region.
A sufficient parallel resource budget is

```math
T_{\parallel}=\max(T_0,T_1),\qquad
Q_{\parallel}\le36+a_0+a_1,\qquad
r_{0j}+r_{1j}\le C_j\quad\text{for every service }j.
```

Thus concurrency can shorten the schedule while increasing simultaneous demand.
The QEC proof above establishes the batch's structure; code distance, physical
surgery correctness and these schedule inequalities require further evidence.
The next example isolates the system-level resource check on an existing
physical protocol; it is not the compiled output of this QEC fixture.

## Fault-tolerant virtual machine design

The VM reads `.sysprog` and the machine independently, then reconstructs two
ledgers: **which qubits are live**, and **which services are occupied over time**.
It recomputes completion and peak demand rather than accepting the compiler's totals.

### `.sysprog` example and resource proof

The [parallel syscall example](FormalRV/Examples/PublicFrames/parallel.sysprog)
runs two copies of a small protocol. Below is the first call's body with its
address parameters set to zero; the full file supplies both calls, the machine
and the gadget contracts. SysProg ranges are inclusive: `ancilla[0:1]` has two qubits.

```python
@0 ns     request_ancilla count=2 ancilla[0:1]
@1000 ns  route ancilla[0:1]
@1500 ns  CNOT ancilla[0:1]
@1700 ns  measure basis=Z ancilla[0] -> syndrome[0]
@1700 ns  measure basis=Z ancilla[1] -> syndrome[1]
@1800 ns  syndrome[0:1] -> decode_syndrome rounds=1
@1800 ns  release_ancilla count=2 ancilla[0:1]
```

**System calls carry costs and dependencies.** Preparation allocates storage
and makes it ready at 1000 ns. Routing finishes at 1500 ns; CNOT at 1700 ns;
measurement records become ready at 1800 ns. Decoding takes another 200 ns.
The qubits can be released after measurement while the decoder processes the
classical records. The call's private-memory reservation lasts until its return
at 2000 ns, even though the physical qubits were released at 1800 ns.

**Parallel calls add demand.** Both calls start at zero, using qubit identities
$`\{0,1\}`$ and $`\{10,11\}`$. The twelve declared ancilla addresses need only
four simultaneously live physical qubits. The machine supplies these capacities:

| Resource | One call | Two concurrent calls |
|---|---:|---:|
| Private qubits | 2 | 4 |
| Gate slots | 1 | 2 |
| Decoder slots | 1 | 2 |
| Ancilla preparation | 2 qubits/µs | 4 qubits/µs |
| Routing | 4 qubits/µs | 8 qubits/µs |
| Classical traffic | 20 bits/µs | 40 bits/µs |

For example, routing two qubits in 500 ns reserves
$`1000\times2/500=4`$ qubits/µs per call. Measuring two bits in 100 ns reserves
$`1000\times2/100=20`$ bits/µs. Gadget contracts reserve their service peaks over
the whole call; concurrent reservations add even when an internal service is idle.

**Check the resource specification.** The saved program declares

```python
spec program:
  resource { qubits: 4 total, runtime: 2000 ns }
```

The check covers live storage and reserved memory, then service loads at every
event boundary and completion after all operations. Both storage bounds must
hold at every time $`t`$:

```math
Q_{\mathrm{live}}(t)\le4,\qquad Q_{\mathrm{reserved}}(t)\le4
```

Let $`A(t)`$ contain the operations whose reservations have started but not yet
finished at time $`t`$. If operation $`i`$ reserves $`d_{ij}`$ units of service
$`j`$, the active reservations must fit that service's capacity:

```math
\sum_{i\in A(t)} d_{ij}\le C_j
```

This bound must hold at every time and for every service. In this example,
the two active calls reserve one decoder each: $`1+1=2`$ decoders.

Finally, both calls finish at 2000 ns:

```math
T_{\mathrm{finish}}=\max(2000,2000)=2000\ \mathrm{ns}
```

The resource VM (`ftq_vm/ocaml`, the evaluator of record) validates the saved
file. The check does not establish the protocol's quantum meaning or fault
tolerance. Reproduce the resource result from the root:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/PublicFrames/parallel.sysprog --json --validate-resources
lake build FormalRV.Examples.QECLanguage.Proof
```

The VM reports `RESOURCE_VALIDATED` with upper bounds of **4 qubits and 2,000 ns**, 2 decoders
reserved and 14 instructions.
See the [syscall examples and resource rules](ftq_vm/README.md) for factories,
conditional corrections and larger decoder jobs.

Small Lean certificates prove selected modeled resource properties. The separate
symbolic VM handles large loops without enumerating each trip. **Its verdict is
conditional on its model and implementation:** the whole VM is not proved sound
in Lean, and the native engine does not establish quantum correctness or full
routing/classical causality. Factory contracts and physical error models remain
explicit assumptions.

## More examples to check by hand

For complete algorithm walkthroughs, follow [Deutsch–Jozsa](FormalRV/Examples/DJ/README.md)
from phase kickback to its measured answer, or the [Cuccaro adder](FormalRV/Examples/Cuccaro/README.md)
from carry propagation to a clean sum. Both include mathematical proofs and resource derivations.

The [worked-example guide](FormalRV/Examples/README.md) maps the main features to
small programs, explicit assumptions, hand calculations and reproduction commands.

| Explore | Detailed examples |
|---|---|
| States, measurement, error budgets and gate optimizations | [Quantum and compiler primer](FormalRV/Examples/Primer/README.md) |
| Parallel surgery, guards, maintenance and code choices | [Feature map and calculations](FormalRV/Examples/README.md#feature-map) |
| Preparation, routing, decoding, feedback and magic factories | [System calls by hand](FormalRV/Examples/SystemAudit/README.md) |
| Parallelism, loops, call memory and returned qubits | [Scheduling comparisons](FormalRV/Examples/SystemScheduling/README.md) |

Each guide separates the result to calculate from the proof or VM check that
supports it, and includes cases that should be refused.

## The paper audits

[`FormalRV/Audit/README.md`](FormalRV/Audit/README.md) lists every audit with its current verified figures:
Gidney–Ekerå 2021, Gidney 2025, Cain–Xu 2026, Zhou et al. 2025, Jacinto–Gouzien–Sangouard 2026, Pinnacle
and Beverland et al. 2022 (in progress), Alice & Bob 2026 (cat qubits, both chips) and IonQ 2026 (in
progress), the textbook-Shor study on the Gidney–Ekerå machine, and the two construction studies that close a
gap (GidneyEkera2021Fixed, Gidney2025Fixed). Each paper guide gives its
assumptions, every identified gap, the saved evidence and the commands that reproduce it. These are audits of
our explicit implementations: a slower compiled schedule is not a lower bound on what the authors could achieve.

## Run a small example

Use the Lean version in [lean-toolchain](lean-toolchain) and Python ≥ 3.10 for the repository checks. Fetch Git LFS data when
cloning—the large audit listings need it. Commands below run from the repository root;
the compiler uses OCaml, Dune ≥ 3 and Zarith (setup in its guide).

```sh
git lfs pull
lake exe cache get
lake build FormalRV.Examples.Primer.Proof FormalRV.Examples.Primer.Resource
dune runtest --root ftq_vm/ocaml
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
