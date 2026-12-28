# Deutsch–Jozsa: a complete worked example

[Project overview](../../../README.md) · [All examples](../README.md) · [Smaller quantum examples](../Primer/README.md)

The program prepares a superposition, queries an oracle, turns the phases of the oracle into bits and records
them. It then resets the input register and keeps the record. This page derives every state, the outcome
probability and the resource counts by hand, and names the Lean theorem for each.

The oracle is a **parity function** selected by a bit mask `a`. For this family the circuit finds the whole mask
with probability one, as in the Bernstein–Vazirani algorithm. This is more than the decision between constant
and balanced that Deutsch–Jozsa asks for. The program does not implement every oracle that the Deutsch–Jozsa
promise allows.

## The program and its specification

[DJ.prog](DJ.prog) in full:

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

`use` imports the oracle from the [Primer](../Primer/primer.prog), and `id` passes it the same wire numbers.
`ensures` says where the quantum state ends; `outcomes` says what the classical record holds. Resetting the data
therefore does not erase the answer. The oracle:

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

`djF` is the XOR of the selected input bits. With bit zero least significant,

```math
f_a(x)=a\cdot x=a_0x_0\oplus a_1x_1\oplus\cdots\oplus a_{n-1}x_{n-1}.
```

For `a = 0` the function is constantly zero. Otherwise flipping one selected input bit flips the output, so half
of the inputs give each value: the function is balanced.

| Register | Role | At `n = 2` |
|---|---|---|
| `q[0,n)` | Input | `q[0]`, `q[1]` |
| `q[n]` | Oracle target, prepared in the minus state | `q[2]` |
| `c[0,n)` | Classical result | `c[0]`, `c[1]` |

Bit `i` of the integer in `|x⟩_q[0,n)` sits on `q[i]`. Kets below are in **wire order** `q[0], q[1]`, so
$`|10\rangle_q`$ is the integer 1. The proofs place the records on wires of their own, from `n + 1` on; for
`n = 2` these are wires 3 and 4. `dim` is the size of the state space in the proof, not a number of physical
qubits.

## Every state for `n = 2`, `a = 1`

The oracle is `CX(0, 2)` and $`f_a(x)=x_0`$. The subscript `t` is `q[2]`.

### 1. Prepare the query

```math
H|0\rangle=\frac{|0\rangle+|1\rangle}{\sqrt2},\qquad
H|1\rangle=\frac{|0\rangle-|1\rangle}{\sqrt2}=|-\rangle.
```

`H` on both inputs, and `X` then `H` on the target, give

```math
\{|00\rangle_q|0\rangle_t\}\;H(0);H(1);X(2);H(2)\;
\left\{\frac{|00\rangle+|10\rangle+|01\rangle+|11\rangle}{2}_q|-\rangle_t\right\}.
```

Each input has amplitude `1/2`.

### 2. The oracle writes a phase

The target is an eigenstate of `X`:

```math
X|-\rangle=\frac{|1\rangle-|0\rangle}{\sqrt2}=-|-\rangle.
```

So an `X` on the target, controlled by `q[0]`, multiplies each term by $`(-1)^{x_0}`$ and leaves the target as
it is.

| Integer `x` | Input in wire order | `f₁(x)` | Phase |
|---:|---|---:|---:|
| 0 | $`\lvert00\rangle_q`$ | 0 | +1 |
| 1 | $`\lvert10\rangle_q`$ | 1 | −1 |
| 2 | $`\lvert01\rangle_q`$ | 0 | +1 |
| 3 | $`\lvert11\rangle_q`$ | 1 | −1 |

```math
\left\{\frac{|00\rangle+|10\rangle+|01\rangle+|11\rangle}{2}_q|-\rangle_t\right\}
\;\mathrm{CX}(0,2)\;
\left\{\frac{|00\rangle-|10\rangle+|01\rangle-|11\rangle}{2}_q|-\rangle_t\right\}.
```

The probabilities have not changed; the answer is in the signs.

### 3. The second `H` layer turns phases into the mask

```math
\frac{|00\rangle-|10\rangle+|01\rangle-|11\rangle}{2}_q
=|-\rangle_{q[0]}|+\rangle_{q[1]}.
```

Since $`H|-\rangle=|1\rangle`$ and $`H|+\rangle=|0\rangle`$,

```math
\{|-\rangle_{q[0]}|+\rangle_{q[1]}|-\rangle_t\}
\;H(0);H(1)\;
\{|10\rangle_q|-\rangle_t\}.
```

### 4. Record the mask and reset the data

`q[0]` reads 1 with certainty, and the record then flips it back to zero:

```math
\{|1\rangle_{q[0]}|0\rangle_{c[0]}\}
\;\mathrm{measure}\ q[0]\to c[0];\ \mathrm{when}\ c[0]:X(0)\;
\{|0\rangle_{q[0]}|1\rangle_{c[0]}\}.
```

`q[1]` reads 0 and its correction is skipped. The whole program gives

```math
\{|00\rangle_q|0\rangle_t|00\rangle_c\}
\;\mathrm{dj}(2,1)\;
\{|00\rangle_q|-\rangle_t|10\rangle_c\}.
```

The data is reset, and $`\Pr[c[0,2)=1]=1`$.

## The proof for every mask

Let $`B=\{0,1\}^n`$ with `n > 0`, and let `a` fit in `n` bits. After the oracle the state is

```math
2^{-n/2}\sum_{x\in B}(-1)^{a\cdot x}|x\rangle_q
\otimes|-\rangle_t\otimes|0^n\rangle_c.
```

With $`H^{\otimes n}|x\rangle=2^{-n/2}\sum_{y\in B}(-1)^{x\cdot y}|y\rangle`$, the amplitude of `y` after the
second `H` layer is

```math
A(y)=2^{-n}\sum_{x\in B}(-1)^{(a\oplus y)\cdot x}.
```

1. **`y = a`.** Every sign is +1, so $`A(a)=1`$.
2. **`y ≠ a`.** Choose a position `j` where they differ and pair `x` with $`x\oplus e_j`$, where $`e_j`$ has
   only bit `j` set. The two signs are opposite, so the sum is zero.

The register is exactly `a`. Measurement records $`a_i`$, and the correction changes the data bit to
$`a_i\oplus a_i=0`$:

```math
\{|0^n\rangle_q|0\rangle_t|0^n\rangle_c\}
\;\mathrm{dj}(n,a)\;
\{|0^n\rangle_q|-\rangle_t|a\rangle_c\}.
```

The oracle is constant exactly when the record is zero. For a general promise oracle `f` with `N₀` zero and `N₁`
one outputs, the amplitude of the all-zero result is $`A_f(0)=(N_0-N_1)/2^n`$: ±1 for a constant function and 0
for a balanced one. This decides the general problem; recovering the mask uses the parity oracle.

In Lean, `djC_correct` ([Proof.lean](Proof.lean)) proves the `ensures` line and `djC_outcomes` the `outcomes`
line of the specification read from `DJ.prog`, for every `n > 0` and `a` that meet `requires`.

## Counting the source

Let `p = popCountBelow(n, a)`, the number of set bits. The oracle call is `p` controlled-X gates, not one gate.

| Part of the program | Clifford gates | Measurements | At `n = 2`, `a = 1` |
|---|---:|---:|---|
| First `H` layer | `n` | 0 | 2 H |
| Target `X`, then `H` | 2 | 0 | 2 gates |
| Parity oracle | `p` | 0 | 1 CX |
| Last `H` layer | `n` | 0 | 2 H |
| Readout and reset | `n` | `n` | 2 conditional X, 2 measurements |
| Total | `3n + 2 + p` | `n` | 9 Clifford, 2 measurements |

There are no T, Toffoli or rotation gates. The count includes every conditional `X`; in this run only one fires.
`dj_specCostOK` ([Resource.lean](Resource.lean)) proves the gate and measurement columns of the specification.
It does not check `depth`, `width`, `ops` and `qubits`. By hand, at this point `ops = 11`, `qubits = width = 3`
and `depth = 6`:

| Layer | Operations |
|---:|---|
| 1 | H on `q[0]`, H on `q[1]`, X on `q[2]` |
| 2 | H on `q[2]` |
| 3 | CX from `q[0]` to `q[2]` |
| 4 | H on both input wires |
| 5 | Measure both input wires |
| 6 | The X corrections selected by the records |

## The compiled program

[DJ.qppm](DJ.qppm) replaces `H` and `CX` by Pauli-product measurements, prepared `|Y+⟩` states and frame
corrections. The readout looks like the source, with shifted record numbers:

```python
  for 0 <= i < n:
    measure Z q[i] -> c[i+n+1]
    when c[i+n+1]:
      frame X q[i]
```

An `H` uses three `|Y+⟩` states, six measurements and six conditional frame updates. A `CX` uses three `|Y+⟩`
states, six measurements and eight frame updates. The printed row
`{ meas: 19·n+6, frame: 21·n+7, magicT: 0, synthEps: 0, bound: upper }` charges a `CX` for every bit of the
mask, set or not:

| Part | Copies | Measurements each | Frame updates each |
|---|---:|---:|---:|
| `H` on inputs (twice) and target | `2n + 1` | 6 | 6 |
| Oracle `CX` | `n` | 6 | 8 |
| Target `X` | 1 | 0 | 1 |
| Measurement and reset | `n` | 1 | 1 |

```math
M\le6(2n+1)+6n+n=19n+6,\qquad F\le6(2n+1)+8n+1+n=21n+7.
```

At `n = 2` this is at most 44 measurements and 49 frame updates. With the actual `p = 1` it is 38 and at most
41. No T states are used.

The file also prints a noise budget under assumed error rates per operation. An `H` or a `CX` has nine noise
locations, three preparations and six measurements, so

```math
N_L=19n+9p+9,\qquad N_T=0,\qquad N_I=V.
```

For `n = 2`, `a = 1` that is 56 locations. The printed row then claims a trace-norm error of at most
$`2(p_LN_L+p_IV)`$ and a success probability of at least $`1-(p_LN_L+p_IV)`$.
[SpecTargets.lean](SpecTargets.lean) proves that this row is the source row with the error terms added. It does
not prove the error rates.

What Lean proves about the compiled files:

| Statement | Theorem |
|---|---|
| `DJ.qppm` is the output of the verified compiler on `DJ.prog` | `dj_artifact_is_the_compilation` ([ArtifactIsTheCompilation.lean](ArtifactIsTheCompilation.lean)) |
| `DJ.qppm` means `DJ.prog`, at `n = 2`, `a = 1` | `dj_artifact_means_source` ([GroundEndpoint.lean](GroundEndpoint.lean)), `dj_branches_mean_source` ([LinkedMeanings.lean](LinkedMeanings.lean)) |
| [DJ.qec](DJ.qec) means `DJ.prog` and records the mask with probability 1, at `n = 2`, `a = 1` | `dj_qec_means_source`, `dj_qec_records_mask` ([CompiledMeansSource.lean](CompiledMeansSource.lean)) |

These statements are about ideal operations. The resource row of `DJ.qppm` lacks the fields `ancilla`, `record`,
`parity` and `embedding`, which the full reader of such rows
([AuthoredResourceColumn.lean](../../QParamSpecPPM/Resources/AuthoredResourceColumn.lean)) requires.

## The physical listing

[DJ.sysprog](DJ.sysprog) has a machine with 9,739 physical qubits and `9*n + 9` data qubits, but no budgets for
the program or its gadgets and no parameter values. It is **not** a resource result, and both VMs refuse it. The
[system page](SYSTEM_SPEC.md) lists the machine and what is missing. The capacity of the machine is not a cost
of the program.

## Check

From the repository root:

```sh
lake env lean FormalRV/Examples/DJ/Proof.lean
lake env lean FormalRV/Examples/DJ/Resource.lean
lake build FormalRV.Examples.DJ.ArtifactIsTheCompilation FormalRV.Examples.DJ.CompiledMeansSource
python3 -m ftq_vm.sysprog FormalRV/Examples/DJ/DJ.sysprog --json
```

`lake env lean` reads the `.prog` file again; `lake build` can reuse an older result when only a program file
has changed. The last command is expected to fail with `MISSING_SPEC`.

A program stage is a folder of small files. To print a stage as one text:

```sh
python3 -X utf8 scripts/program_sources.py join FormalRV/Examples/DJ/DJ.prog
python3 -X utf8 scripts/program_sources.py join FormalRV/Examples/Primer/primer.prog
python3 -X utf8 scripts/program_sources.py join FormalRV/Examples/DJ/DJ.qppm
```

`DJLegacy.*` is an older form of the program with its compiled stages. [Parsed.lean](Parsed.lean) and
[PPMResource.lean](PPMResource.lean) prove statements about it.
