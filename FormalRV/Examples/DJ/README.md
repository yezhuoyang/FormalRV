# Deutsch–Jozsa: a complete worked example

[Project overview](../../../README.md) · [All examples](../README.md) · [Smaller quantum examples](../Primer/README.md)

This example prepares a superposition, queries a parity oracle, converts its
phases back into bits, and records the answer. It then resets the input register
while preserving that answer. We derive the complete computation below, including
its intermediate states, measurement result and resource counts.

The implemented oracle is a **linear parity function** selected by a bit mask
`a`. For this family, the circuit recovers the entire mask with probability one:
a Bernstein–Vazirani-style result, stronger than the constant-versus-balanced
decision needed by Deutsch–Jozsa. It does not implement every possible
Deutsch–Jozsa promise oracle.

## The actual program and specification

Here is the complete [DJ.prog](DJ.prog) source, including its library import:

```python
use ../Primer/primer.prog

params  n, a

map id()(i) = i

define djDepth(n, a)       = if popCountBelow(n, a) = 0 then 4 else popCountBelow(n, a) + 5

program dj[q: n + 1, c: n]:
  for 0 ≤ i < n:
    H(i)
  X(n)
  H(n)
  djOracle(n, a) @ id()
  for 0 ≤ i < n:
    H(i)
  for 0 ≤ i < n:
    measure i ↦ c[i]
    when c[i]:
      X(i)

spec dj:
  requires   0 < n  ∧  n + 1 + n ≤ dim  ∧  12*n + 8 ≤ dim  ∧  a < 2^n
  assumes    {{ |0⟩_q[0, n+1) }}
  ensures    {{ |0⟩_q[0,n) ⊗ |−⟩_q[n] }}
  outcomes   Pr[ c[0,n) = a ] = 1
  resource   { toffoli: 0, t: 0, clifford: 3*n + 2 + popCountBelow(n, a), rot: 0, meas: n,
               depth: djDepth(n, a), width: n + 1, ops: 4*n + 2 + popCountBelow(n, a),
               qubits: n + 1 }
```

`use` imports the oracle and arithmetic definitions from the
[Primer](../Primer/primer.prog); it does not paste a second algorithm into the
program. The identity map passes the same wire indices to the oracle.

The two output clauses serve different purposes. `ensures` says where the
quantum state ends. `outcomes` says what the classical record contains. Resetting
the data qubits therefore does not erase the answer.

## Oracle and register layout

The imported oracle is also small enough to show in full:

```python
gadget djOracle[q: n+1](n, a):
  for 0 ≤ i < n:
    if (a >> i) % 2 = 1:
      CX(i, n)

spec djOracle:
  ∀ x < 2^n .
    requires   n + 1 ≤ dim
    assumes    {{ |x⟩_q[0,n) ⊗ |−⟩_q[n] }}
    ensures    {{ (-1)^(djF(n, a, x)) * ( |x⟩_q[0,n) ⊗ |−⟩_q[n] ) }}
    outcomes   none
    resource   { toffoli: 0, t: 0, clifford: popCountBelow(n, a), rot: 0, meas: 0,
                 depth: popCountBelow(n, a), ops: popCountBelow(n, a),
                 qubits: (if popCountBelow(n, a) = 0 then 0 else popCountBelow(n, a) + 1) }
```

The header definitions make `djF` the XOR of the selected input bits. Write
$`a_i`$ and $`x_i`$ for bit `i`, with bit zero least significant:

```math
f_a(x)=a\cdot x=a_0x_0\oplus a_1x_1\oplus\cdots\oplus a_{n-1}x_{n-1}.
```

If `a = 0`, the function is constantly zero. Otherwise, choose a set bit of
`a`. Flipping that input bit pairs every zero-output input with a one-output
input, so exactly half the inputs give each result: the function is balanced.
The source has no extra constant term, so the constantly-one oracle and general
nonlinear balanced functions are outside this implemented family.

| Register | Role | At `n = 2` |
|---|---|---|
| `q[0,n)` | Input register | `q[0]`, `q[1]` |
| `q[n]` | Oracle target, prepared in the minus state | `q[2]` |
| `c[0,n)` | Retained classical result | `c[0]`, `c[1]` |

Ranges in these source assertions are half open. Bit `i` of the integer in
`|x⟩_q[0,n)` is placed on `q[i]`. Thus the integer `a = 1` at `n = 2` means
`q[0] = 1`, `q[1] = 0` before readout, and `c[0] = 1`, `c[1] = 0` afterwards.

In the calculations below, a two-character ket is written in **wire order**
`q[0], q[1]`: $`|10\rangle_q=|1\rangle_{q[0]}|0\rangle_{q[1]}`$.
That is the integer 1 in the source's band convention, although an ordinary
most-significant-bit-first binary numeral writes it as `01`. We use the same
wire order for the two classical bits.

The proof represents source records on separate wires starting at `n + 1`.
For `n = 2`, its record wires are 3 and 4. The parameter `dim` is the ambient
semantic register size, not the number of physical qubits in a fault-tolerant
machine. The written source precondition permits `dim = 32` in this example;
the compiled interpretation below needs a larger layout.

## State-by-state proof for `n = 2`, `a = 1`

Only bit zero of `a` is set, so the oracle consists of `CX(0, 2)` and computes
$`f_a(x)=x_0`$. Let the subscript `t` denote `q[2]`. Unmentioned workspace and
record wires begin in zero under the source assertion's interpretation.

### 1. Prepare the query

The elementary rules are

```math
H|0\rangle=\frac{|0\rangle+|1\rangle}{\sqrt2},\qquad
H|1\rangle=\frac{|0\rangle-|1\rangle}{\sqrt2}=|-\rangle.
```

Apply H to the two input wires. The first Hoare triple is

```math
\{|00\rangle_q|0\rangle_t\}\;H(0);H(1)\;
\left\{\frac{|00\rangle+|10\rangle+|01\rangle+|11\rangle}{2}_q|0\rangle_t\right\}.
```

The target preparation has its own two steps:

```math
\{|0\rangle_t\}\;X(2)\;\{|1\rangle_t\},\qquad
\{|1\rangle_t\}\;H(2)\;\{|-\rangle_t\}.
```

These gates leave the input register unchanged. The frame rule and sequence
rule therefore give the full state just before the oracle:

```math
\frac{|00\rangle+|10\rangle+|01\rangle+|11\rangle}{2}_q
\otimes|-\rangle_t\otimes|00\rangle_c.
```

All four query inputs have amplitude `1/2` and probability `1/4`.

### 2. Convert the oracle's bit flip into a phase

The target is an X eigenstate with eigenvalue minus one:

```math
X|-\rangle=\frac{|1\rangle-|0\rangle}{\sqrt2}=-|-\rangle.
```

Consequently, applying X to the target conditionally on `q[0]` multiplies each
query term by $`(-1)^{x_0}`$. The target itself remains in the minus state.

| Integer `x` | Wire-order input | `f₁(x)` | Phase |
|---:|---|---:|---:|
| 0 | $`\lvert00\rangle_q`$ | 0 | +1 |
| 1 | $`\lvert10\rangle_q`$ | 1 | −1 |
| 2 | $`\lvert01\rangle_q`$ | 0 | +1 |
| 3 | $`\lvert11\rangle_q`$ | 1 | −1 |

This yields an explicit oracle triple:

```math
\left\{\frac{|00\rangle+|10\rangle+|01\rangle+|11\rangle}{2}_q|-\rangle_t\right\}
\;\mathrm{CX}(0,2)\;
\left\{\frac{|00\rangle-|10\rangle+|01\rangle-|11\rangle}{2}_q|-\rangle_t\right\}.
```

The query probabilities have not changed yet: every amplitude still has
magnitude `1/2`. The answer is encoded in their relative signs.

### 3. Turn the phases into the mask

Factor the query state after the oracle:

```math
\frac{|00\rangle-|10\rangle+|01\rangle-|11\rangle}{2}_q
=|-\rangle_{q[0]}|+\rangle_{q[1]}.
```

Since $`H|-\rangle=|1\rangle`$ and $`H|+\rangle=|0\rangle`$, the final H layer
has the triple

```math
\{|-\rangle_{q[0]}|+\rangle_{q[1]}|-\rangle_t\}
\;H(0);H(1)\;
\{|10\rangle_q|-\rangle_t\}.
```

All amplitude is now on the integer-one query state. Measuring immediately
would return the mask with probability one.

### 4. Record the mask and reset the data

The source combines measurement with a conditional reset. On `q[0]`, the
outcome is certainly 1; on `q[1]`, it is certainly 0:

```math
\{|1\rangle_{q[0]}|0\rangle_{c[0]}\}
\;\mathrm{measure}\ q[0]\to c[0]\;
\{|1\rangle_{q[0]}|1\rangle_{c[0]}\}.
```

```math
\{|1\rangle_{q[0]}|1\rangle_{c[0]}\}
\;\mathrm{when}\ c[0]:X(0)\;
\{|0\rangle_{q[0]}|1\rangle_{c[0]}\}.
```

```math
\{|0\rangle_{q[1]}|0\rangle_{c[1]}\}
\;\mathrm{measure}\ q[1]\to c[1];\ \mathrm{when}\ c[1]:X(1)\;
\{|0\rangle_{q[1]}|0\rangle_{c[1]}\}.
```

The second correction is skipped. None of these commands touches `t`.
Composing all the displayed triples gives the complete program assertion:

```math
\{|00\rangle_q|0\rangle_t|00\rangle_c\}
\;\mathrm{dj}(2,1)\;
\{|00\rangle_q|-\rangle_t|10\rangle_c\}.
```

The ket on `c` describes a classical basis record. In density-matrix notation,
the final retained joint state is

```math
|00\rangle\langle00|_q\otimes|-\rangle\langle-|_t
\otimes|10\rangle\langle10|_c.
```

This establishes both the reset postcondition and
$`\Pr[c[0,2)=1]=1`$. The calculation follows every command in the saved source;
it does not stop at the pre-measurement state.

## General proof for every mask

Let $`B=\{0,1\}^n`$, with positive `n`, and let `a` fit in `n` bits. The dot
product below is modulo two. Preparation yields

```math
2^{-n/2}\sum_{x\in B}|x\rangle_q\otimes|-\rangle_t\otimes|0^n\rangle_c.
```

Every selected controlled-X contributes the phase of its control bit. Their
product is $`(-1)^{a\cdot x}`$, so the oracle gives

```math
2^{-n/2}\sum_{x\in B}(-1)^{a\cdot x}|x\rangle_q
\otimes|-\rangle_t\otimes|0^n\rangle_c.
```

The H transform of a basis input is

```math
H^{\otimes n}|x\rangle=2^{-n/2}\sum_{y\in B}(-1)^{x\cdot y}|y\rangle.
```

Therefore the amplitude of output `y` after the second H layer is

```math
A(y)=2^{-n}\sum_{x\in B}(-1)^{(a\oplus y)\cdot x}.
```

There are exactly two cases:

1. **`y = a`.** Every sign is +1. There are $`2^n`$ summands, so $`A(a)=1`$.
2. **`y ≠ a`.** Choose a position `j` where they differ. Pair `x` with
   $`x\oplus e_j`$, where $`e_j`$ has only bit `j` set. The two signs are
   opposite, every input occurs in one pair, and the sum is zero.

Thus the query register is exactly `a`. For each bit, measurement records
$`a_i`$ and the conditional X changes the data bit to
$`a_i\oplus a_i=0`$. The general final assertion is

```math
\{|0^n\rangle_q|0\rangle_t|0^n\rangle_c\}
\;\mathrm{dj}(n,a)\;
\{|0^n\rangle_q|-\rangle_t|a\rangle_c\}.
```

The oracle is constant precisely when the retained record is zero. For an
arbitrary Deutsch–Jozsa promise oracle `f`, the all-zero output amplitude would
instead be

```math
A_f(0)=\frac{N_0-N_1}{2^n},
```

where `N₀` and `N₁` count its zero and one outputs. A constant function gives
amplitude +1 or −1; a balanced function gives zero. That explains the general
decision algorithm, while the stronger mask-recovery proof above uses this
repository's specific linear oracle.

## Source resource census

Let `p = popCountBelow(n, a)`. One oracle call expands into `p` controlled-X
gates; treating the call as one physical gate would miss its cost.

| Source component | Clifford operations | Measurements | At `n = 2`, `a = 1` |
|---|---:|---:|---|
| First H layer | `n` | 0 | 2 H |
| Target X, then H | 2 | 0 | 2 gates |
| Parity oracle | `p` | 0 | 1 CX |
| Final H layer | `n` | 0 | 2 H |
| Readout and conditional reset | `n` | `n` | 2 conditional X bodies, 2 measurements |
| Total | `3n + 2 + p` | `n` | 9 Clifford, 2 measurements |

There are no T gates, Toffoli gates or non-Clifford rotations. The source cost
model counts every conditional X body; it does not claim that every correction
executes. In the worked run only one reset correction fires.

[Resource.lean](Resource.lean) proves the Clifford/measurement census against
the parsed source. The source also declares `ops = 11`, `qubits = 3`, `depth = 6`
and `width = 3` at this point. A six-layer logical schedule is easy to exhibit:

| Layer | Available operations |
|---:|---|
| 1 | H on `q[0]`, H on `q[1]`, X on `q[2]` |
| 2 | H on `q[2]` |
| 3 | CX from `q[0]` to `q[2]` |
| 4 | H on both input wires |
| 5 | Measure both input wires |
| 6 | Apply their record-selected X corrections |

The first layer has width three. This is a logical operation schedule, without
machine timings. The cited source cost theorem does **not** check the `depth`,
`width`, `ops` or `qubits` fields; its supported columns are the gate and
measurement counts. A nanosecond runtime or physical-qubit budget needs a
separate lower-level argument.

## Compiled PPM behavior and error scope

[DJ.qppm](DJ.qppm) replaces H and CX by Pauli-product measurements, prepared
resources and record-selected frame corrections. Its readout remains recognizable:

```python
  for 0 <= i < n:
    measure Z q[i] -> c[i+n+1]
    when c[i+n+1]:
      frame X q[i]
```

The shifted record handles agree with the source record placement described
above. The compilation proof must preserve these records as well as the quantum
state; getting only the marginal data state right would lose the algorithm's answer.

[CompiledTheorem.lean](CompiledTheorem.lean) contains a complete **ideal PPM
semantic theorem**: after the stated clean-workspace/layout conditions, the
interpreted target satisfies the exact source state and probability assertions.
Its canonical embedding reserves

```math
(2n+1)+(9n+3)+(27n+9)+1=38n+14
```

semantic wires for retained data/records, fresh prepared resources, internal
records and one reusable parity helper. At `n = 2` this is `5 + 21 + 63 + 1 = 90`.
This is a sufficient interpreter layout, not a count of 90 physical code qubits.
The theorem's synthesis and probability approximation budgets are zero: this
algorithm uses exact Clifford operations in its ideal semantics.

The artifact separately prints a **conditional noise budget**. Its header gives

```math
N_L=19n+9p+9,\qquad N_T=0,\qquad N_I=V.
```

For `n = 2`, `a = 1`, that is 56 logical noise locations. Under the declared
per-location noise assumptions, the printed row requests trace-norm error at
most $`2(p_LN_L+p_IV)`$ and success probability at least
$`1-(p_LN_L+p_IV)`$. A zero ideal approximation budget does not remove this
logical-error term. The text-transport proof in [SpecTargets.lean](SpecTargets.lean)
checks how this noisy row is derived; it does not supply a physical noise model.

### PPM reservations and current checker boundary

The saved program declares:

```python
resource   { meas: 19·n+6, frame: 21·n+7, magicT: 0, synthEps: 0, bound: upper }
```

Count the actual templates to obtain these formulas. An H uses three prepared
Y states, six measurements and six possible frame corrections. A CX uses three
prepared Y states, six measurements and eight possible frame corrections.
The upper-bound counter includes the guarded CX body at every oracle iteration:

| Compiled component | Reserved copies | Measurements per copy | Frames per copy |
|---|---:|---:|---:|
| Input, output and target H | `2n + 1` | 6 | 6 |
| Oracle CX body | `n` | 6 | 8 |
| Target X | 1 | 0 | 1 |
| Recorded measurement and reset | `n` | 1 | 1 |

```math
M\le6(2n+1)+6n+n=19n+6.
```

```math
F\le6(2n+1)+8n+1+n=21n+7.
```

At `n = 2`, these are ceilings of 44 measurements and 49 frame instructions,
with no T states. Specializing the mask replaces the reserved `n` oracle copies
by `p`. For our `p = 1`, that gives 38 measurement commands and at most 41 frame
instructions. Frame reservations still include conditional corrections that
may not fire. Prepared Y states are Clifford resources; they are not T states
and contribute logical noise locations in the header's model.

[CompiledResources.lean](CompiledResources.lean) contains the intended proof of
these ceilings and the layout equation above. **The current saved resource row
is missing the four fields `ancilla`, `record`, `parity` and `embedding` required
by its strict reader.** Do not treat a cached instance of that theorem as a
fresh validation of the present artifact. The reproducibility notes below
also record a module-import collision affecting the compiled semantic endpoint.

## Physical machine and remaining obligations

The [system specification guide](SYSTEM_SPEC.md) records the current saved
listing's obligations. The machine has a capacity of 9,739 physical qubits and
uses a test timing profile. Capacity is not an achieved program cost.

The saved physical listing contains a factory specification, but no program
or gadget resource contracts and no parameter witness. Its resident data count
is `9*n + 9`, distinct from the PPM interpreter's semantic embedding above.
The VM currently rejects it with `missing required declarations: spec program`.
An older [SystemSpec.lean](SystemSpec.lean) expects declarations that are no
longer present; its surface-round result must not be treated as a fresh
certificate of this listing. No whole-DJ physical runtime or qubit bound is
established here.

## Reproduce and inspect the evidence

Run these from the repository root. The shared reader joins each stage's
`sources` list, so these commands show the complete authored or generated text:

```sh
python -X utf8 scripts/program_sources.py join FormalRV/Examples/DJ/DJ.prog
python -X utf8 scripts/program_sources.py join FormalRV/Examples/Primer/primer.prog
python -X utf8 scripts/program_sources.py join FormalRV/Examples/DJ/DJ.qppm
```

The main mathematical endpoints are the source channel and outcome proofs in
[Proof.lean](Proof.lean), the parsed gate census in [Resource.lean](Resource.lean),
and the intended whole-target theorem in [CompiledTheorem.lean](CompiledTheorem.lean).
They are distinct obligations; one successful cost check cannot replace the
state or outcome proof.

With the pinned Lean environment installed, the source proof can be checked by
re-elaborating its reader directly:

```sh
lake env lean FormalRV/Examples/DJ/Proof.lean
lake env lean FormalRV/Examples/DJ/Resource.lean
```

Both source commands were freshly run successfully for this documentation update.
An ordinary cached build may miss changes to external program stages. Direct
re-elaboration is useful when checking that a proof still describes the saved
source, rather than just importing an older compiled constant.

The physical checks currently demonstrate a missing obligation:

```sh
python -X utf8 scripts/artifact_checks/check_sysprog_specs.py --root FormalRV/Examples/DJ
python -m ftq_vm.sysprog FormalRV/Examples/DJ/DJ.sysprog --json
```

**Expected: rejection.** The detailed VM reports `MISSING_SPEC`; this is a useful
negative result, not a reproducible physical resource total.

To refresh dependencies for the ideal compiled semantic theorem, the intended
target is:

```sh
lake build FormalRV.Examples.DJ.CompiledTheorem
```

This documentation update did not obtain a fresh replay of that endpoint:
the local build cache contains conflicting old and relocated
`CompilationChecks.complete` declarations. The old source module is absent
from `main`; this is a local cache obstacle, not evidence that the mathematical
theorem is false.

The resource-column issue is separate and concerns the saved source itself:
the current PPM parser reads only the five printed fields, while the strict
checker requires all nine. Its compiled module was also unavailable in this
environment. Refreshing dependencies alone cannot supply the four missing
artifact fields. The guide therefore reports the printed ceilings and their
intended proof source without claiming fresh resource admission.

The mathematical derivation above was additionally checked by finite state
and parity calculations. Those checks catch sign, bit-order and arithmetic
mistakes; they supplement the general proof rather than replacing it.
