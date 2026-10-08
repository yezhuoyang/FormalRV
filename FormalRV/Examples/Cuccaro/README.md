# Cuccaro adder: carries, cleanup, and a complete proof

[Examples](../README.md) · [Arithmetic library](../../Arithmetic/Cuccaro/README.md) · [Compiler](../../../compiler/README.md) · [VM](../../../ftq_vm/README.md)

The Cuccaro adder adds two quantum registers using one extra carry wire. It
temporarily stores carries inside the input register, then runs backward through
the bits to write the sum and restore that register. This guide follows the
actual [Cuccaro source](../../Arithmetic/Cuccaro/cuccaro.prog): the local gates,
all steps of a three-bit addition, the general Hoare proof, and the source cost.

The example computes addition **modulo** $`2^n`$. It preserves the first operand
and returns the carry wire to zero; it does not return an overflow bit.

## Register layout and specification

For `base = 0`, the source interleaves the target register $`V`$ and the preserved
register $`U`$. Each register is little endian: its first wire has weight one.

```text
wire address:    q[0]  q[1]  q[2]  q[3]  q[4]  q[5]  q[6]
input role:       c₀    v₀    u₀    v₁    u₁    v₂    u₂
output role:      0     s₀    u₀    s₁    u₁    s₂    u₂
bit weight:             1     1     2     2     4     4
```

For general `base`, write $`A_i=q[\mathrm{base}+2i]`$ and
$`B_i=q[\mathrm{base}+2i+1]`$. Initially $`A_0=0`$, $`B_i=v_i`$, and
$`A_{i+1}=u_i`$. Thus a carry wire at one stage is an input wire at the next.
The target is $`V=(B_0,\ldots,B_{n-1})`$ and the preserved register is
$`U=(A_1,\ldots,A_n)`$.

This is the complete adder body and its authored specification. Code blocks use
Python highlighting for the project's own DSL; they are not Python programs.

```python
gadget ccAdder[q: base + 2*n + 1](n, base):
  ccMajChain(n, base) @ id()
  ccUmaChainRev(n, base) @ id()
spec ccAdder:
  ∀ u < 2^n . ∀ v < 2^n .
    requires   0 < n  ∧  base + (2 * n) + 1 ≤ dim
    assumes    {{ |0⟩_q[base] ⊗ |v⟩_q[base+1, base + (2 * n) : 2)
                    ⊗ |u⟩_q[base+2, base + (2 * n) + 1 : 2) }}
    ensures    {{ |0⟩_q[base] ⊗ |(u + v) % 2^n⟩_q[base+1, base + (2 * n) : 2)
                    ⊗ |u⟩_q[base+2, base + (2 * n) + 1 : 2) }}
    outcomes   none
    resource   { toffoli: 2 * n, t: 14 * n, clifford: 4 * n, rot: 0, meas: 0,
                 depth: (5 * n) + 1, toffdepth: 2 * n, ops: 6 * n,
                 qubits: (2 * n) + 1 }
```

A band `[start, stop : 2)` selects every second wire, excluding `stop`.
`@ id()` retains the displayed wire addresses. The size premise keeps every
address in range; the interleaving makes the three wires of each cell distinct.
There are no measurements or classical outcomes.

In the proof below, $`\{\lvert\psi\rangle\}\ C\ \{\lvert\phi\rangle\}`$
means that executing $`C`$ maps the asserted input state to the asserted output
state. The desired triple is:

```math
\{\lvert0\rangle_{A_0}\lvert v\rangle_V\lvert u\rangle_U\}\ \mathrm{ccAdder}(n,\mathrm{base})\ \{\lvert0\rangle_{A_0}\lvert(u+v)\bmod 2^n\rangle_V\lvert u\rangle_U\}.
```

## Two local cells

### MAJ: compute the next carry

The source defines the majority bit by:

```python
define maj3(u, v, w)           = w ⊕ ((u ⊕ w) * (v ⊕ w))
```

For bits, `⊕` is XOR and multiplication is AND. When $`w=0`$, this expression
is $`uv`$; when $`w=1`$, it is $`u\lor v`$. It therefore returns one exactly
when at least two input bits are one.

```python
gadget ccMAJ[q: a + b + cw + 1](a, b, cw):
  CX(cw, b)
  CX(cw, a)
  CCX(a, b, cw)
spec ccMAJ:
  ∀ u < 2 . ∀ v < 2 . ∀ w < 2 .
    requires   a ≠ b  ∧  a ≠ cw  ∧  b ≠ cw
               ∧  a < dim  ∧  b < dim  ∧  cw < dim
    assumes    {{ |u⟩_q[a] ⊗ |v⟩_q[b] ⊗ |w⟩_q[cw] }}
    ensures    {{ |u ⊕ w⟩_q[a] ⊗ |v ⊕ w⟩_q[b] ⊗ |maj3(u, v, w)⟩_q[cw] }}
    outcomes   none
    resource   { toffoli: 1, t: 7, clifford: 2, rot: 0, meas: 0,
                 depth: 3, toffdepth: 1, width: 1, ops: 3 }
```

Use $`x,y,z`$ for the input bits on `(a,b,cw)`. Each gate supplies one Hoare
step, since `CX(control,target)` XORs its control into its target and `CCX`
XORs the AND of its controls into its target:

```math
\{\lvert x,y,z\rangle\}\ \mathrm{CX}(c_w,b)\ \{\lvert x,y\oplus z,z\rangle\}.
```

```math
\{\lvert x,y\oplus z,z\rangle\}\ \mathrm{CX}(c_w,a)\ \{\lvert x\oplus z,y\oplus z,z\rangle\}.
```

```math
\{\lvert x\oplus z,y\oplus z,z\rangle\}\ \mathrm{CCX}(a,b,c_w)\ \{\lvert x\oplus z,y\oplus z,z\oplus((x\oplus z)(y\oplus z))\rangle\}.
```

The last coordinate is $`m=\mathrm{maj3}(x,y,z)`$. Sequential composition gives
the stated `ccMAJ` specification.

### UMA: restore an input and write a sum bit

```python
gadget ccUMA[q: a + b + cw + 1](a, b, cw):
  CCX(a, b, cw)
  CX(cw, a)
  CX(a, b)
spec ccUMA:
  ∀ u < 2 . ∀ v < 2 . ∀ w < 2 .
    requires   a ≠ b  ∧  a ≠ cw  ∧  b ≠ cw
               ∧  a < dim  ∧  b < dim  ∧  cw < dim
    assumes    {{ |u⟩_q[a] ⊗ |v⟩_q[b] ⊗ |w⟩_q[cw] }}
    ensures    {{ |u ⊕ (w ⊕ (u * v))⟩_q[a]
                    ⊗ |v ⊕ (u ⊕ (w ⊕ (u * v)))⟩_q[b]
                    ⊗ |w ⊕ (u * v)⟩_q[cw] }}
    outcomes   none
    resource   { toffoli: 1, t: 7, clifford: 2, rot: 0, meas: 0,
                 depth: 3, toffdepth: 1, width: 1, ops: 3 }
```

Let $`r=z\oplus xy`$. The three intermediate states are:

```math
\lvert x,y,z\rangle\ \xrightarrow{\mathrm{CCX}(a,b,c_w)}\ \lvert x,y,r\rangle\ \xrightarrow{\mathrm{CX}(c_w,a)}\ \lvert x\oplus r,y,r\rangle\ \xrightarrow{\mathrm{CX}(a,b)}\ \lvert x\oplus r,y\oplus x\oplus r,r\rangle.
```

Apply this to a MAJ output, substituting $`x\oplus z,y\oplus z,m`$ for the
three UMA inputs. Its first gate recovers $`z`$, because
$`m\oplus((x\oplus z)(y\oplus z))=z`$. Its second gate recovers $`x`$;
its third writes $`x\oplus y\oplus z`$. Hence:

```math
\{\lvert x\oplus z,y\oplus z,m\rangle\}\ \mathrm{UMA}\ \{\lvert x,x\oplus y\oplus z,z\rangle\}.
```

UMA means *unmajority and add*. It restores the first and third bits while
changing the middle bit to their three-bit sum modulo two. This table checks
all eight local inputs; strings are in `(a,b,cw)` order.

| Input | After MAJ | After MAJ then UMA |
|---|---|---|
| `000` | `000` | `000` |
| `001` | `110` | `011` |
| `010` | `010` | `010` |
| `011` | `101` | `001` |
| `100` | `100` | `110` |
| `101` | `011` | `101` |
| `110` | `111` | `100` |
| `111` | `001` | `111` |

## Forward carries and reverse cleanup

The forward loop visits bit positions `0, 1, …, n-1`. The reverse loop visits
`n-1, …, 1, 0`. Their complete source contracts expose the intermediate state:

```python
gadget ccMajChain[q: base + 2*n + 1](n, base):
  for 0 ≤ k < n headfirst:
    ccMAJ(base+2*k, base+2*k+1, base+2*k+2) @ id()
spec ccMajChain:
  ∀ u < 2^n . ∀ v < 2^n .
    requires   0 < n  ∧  base + (2 * n) + 1 ≤ dim
    assumes    {{ |0⟩_q[base] ⊗ |v⟩_q[base+1, base + (2 * n) : 2)
                    ⊗ |u⟩_q[base+2, base + (2 * n) + 1 : 2) }}
    ensures    {{ |majWord(n, u, v, 0)⟩_q[base, base + (2 * n) : 2)
                    ⊗ |xorN(n, u, v)⟩_q[base+1, base + (2 * n) : 2)
                    ⊗ |carryAt(n, u, v, 0)⟩_q[base + (2 * n)] }}
    outcomes   none
    resource   { toffoli: n, t: 7 * n, clifford: 2 * n, rot: 0, meas: 0,
                 depth: (2 * n) + 1, toffdepth: n, ops: 3 * n,
                 qubits: (2 * n) + 1 }
```

```python
gadget ccUmaChainRev[q: base + 2*n + 1](n, base):
  for n > k ≥ 0:
    ccUMA(base+2*k, base+2*k+1, base+2*k+2) @ id()
spec ccUmaChainRev:
  ∀ u < 2^n . ∀ v < 2^n .
    requires   0 < n  ∧  base + (2 * n) + 1 ≤ dim
    assumes    {{ |majWord(n, u, v, 0)⟩_q[base, base + (2 * n) : 2)
                    ⊗ |xorN(n, u, v)⟩_q[base+1, base + (2 * n) : 2)
                    ⊗ |carryAt(n, u, v, 0)⟩_q[base + (2 * n)] }}
    ensures    {{ |0⟩_q[base] ⊗ |(u + v) % 2^n⟩_q[base+1, base + (2 * n) : 2)
                    ⊗ |u⟩_q[base+2, base + (2 * n) + 1 : 2) }}
    outcomes   none
    resource   { toffoli: n, t: 7 * n, clifford: 2 * n, rot: 0, meas: 0,
                 depth: 3 * n, toffdepth: n, ops: 3 * n,
                 qubits: (2 * n) + 1 }
```

Here `carryAt(i,u,v,0)` is $`c_i`$ in ordinary binary addition, `xorN` packs
$`u_i\oplus v_i`$, and `majWord` packs $`c_i\oplus u_i`$. The highest carry
$`c_n`$ is held separately on $`A_n`$ until cleanup.

## Complete three-bit execution

Take `ccAdder(3,0)`, $`u=2=010_2`$ and $`v=3=011_2`$. The mathematical carry
calculation is independent of the temporary wire encoding:

| Bit $`i`$ | $`u_i`$ | $`v_i`$ | Carry in $`c_i`$ | Sum $`s_i`$ | Carry out $`c_{i+1}`$ |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 0 | 1 | 0 |
| 1 | 1 | 1 | 0 | 0 | 1 |
| 2 | 0 | 0 | 1 | 1 | 0 |

Every string below lists **source wires `q[0]` through `q[6]` from left to
right**. It is not a conventional big-endian integer representation.

| Stage | Active triple before → after | All seven wires afterward |
|---|---|---|
| Input | carry `0`, target `110`, preserved input `010` | `0101100` |
| MAJ at bit 0: `(q[0],q[1],q[2])` | `010 → 010` | `0101100` |
| MAJ at bit 1: `(q[2],q[3],q[4])` | `011 → 101` | `0110100` |
| MAJ at bit 2: `(q[4],q[5],q[6])` | `100 → 100` | `0110100` |
| UMA at bit 2 | `100 → 110` | `0110110` |
| UMA at bit 1 | `101 → 001` | `0100110` |
| UMA at bit 0 | `010 → 010` | `0100110` |

For a gate-by-gate check, apply XOR only when the listed controls are one.
An unchanged basis state still incurs the gate's resource cost.

| Step | Gate | All seven wires afterward |
|---|---|---|
| 1 | `CX(2,1)` | `0101100` |
| 2 | `CX(2,0)` | `0101100` |
| 3 | `CCX(0,1,2)` | `0101100` |
| 4 | `CX(4,3)` | `0100100` |
| 5 | `CX(4,2)` | `0110100` |
| 6 | `CCX(2,3,4)` | `0110100` |
| 7 | `CX(6,5)` | `0110100` |
| 8 | `CX(6,4)` | `0110100` |
| 9 | `CCX(4,5,6)` | `0110100` |
| 10 | `CCX(4,5,6)` | `0110100` |
| 11 | `CX(6,4)` | `0110100` |
| 12 | `CX(4,5)` | `0110110` |
| 13 | `CCX(2,3,4)` | `0110110` |
| 14 | `CX(4,2)` | `0100110` |
| 15 | `CX(2,3)` | `0100110` |
| 16 | `CCX(0,1,2)` | `0100110` |
| 17 | `CX(2,0)` | `0100110` |
| 18 | `CX(0,1)` | `0100110` |

Read the result from the register layout: $`q[0]=0`$,
$`q[1]+2q[3]+4q[5]=1+0+4=5`$, and
$`q[2]+2q[4]+4q[6]=0+2+0=2`$. Both restoration requirements hold.

**Overflow example.** For $`u=3`$ and $`v=5`$, all three outgoing carries are
one. The same six cells give:

```text
input       MAJ₀        MAJ₁        MAJ₂        UMA₂        UMA₁        UMA₀
0110110  →  1010110  →  1001110  →  1001111  →  1001100  →  1010100  →  0010100
```

The result has target `000`, preserved input `110` in little-endian order,
and carry zero: $`(3+5)\bmod8=0`$. The temporary overflow on `q[6]` is
replaced by the original high input bit during cleanup.

**Order matters.** Replacing the descending UMA loop with an ascending one is
incorrect. For `n=3,u=1,v=0`, the correct output is `0110000`; the altered loop
produces `0111000`, whose target value is three. A lower cell must wait for the
higher cell to return its carry.

## Hoare proof for every width

Fix positive $`n`$, valid register bounds, and $`n`$-bit inputs $`u,v`$.
Define the carry and sum bits by:

```math
c_0=0,\qquad c_{i+1}=\mathrm{maj3}(c_i,v_i,u_i),\qquad s_i=u_i\oplus v_i\oplus c_i.
```

The local arithmetic identity is $`u_i+v_i+c_i=s_i+2c_{i+1}`$; its four possible
integer sums are 0, 1, 2, and 3. We use the cell triples to prove two loop rules.

### 1. Forward-loop invariant

Let $`F_k`$ assert the following wire values after exactly $`k`$ MAJ cells:

| Wires | Assertion in $`F_k`$ |
|---|---|
| Processed positions $`0\le i\lt k`$ | $`A_i=c_i\oplus u_i`$, $`B_i=v_i\oplus u_i`$ |
| Boundary wire | $`A_k=c_k`$ |
| Unprocessed positions $`k\le i\lt n`$ | $`B_i=v_i`$, $`A_{i+1}=u_i`$ |

At $`k=0`$, the processed range is empty and $`F_0`$ is exactly the input
assertion. If $`F_k`$ holds, the next cell sees
$`(A_k,B_k,A_{k+1})=(c_k,v_k,u_k)`$. In that wire order, the MAJ triple is:

```math
\{\lvert c_k,v_k,u_k\rangle\}\ \mathrm{MAJ}(A_k,B_k,A_{k+1})\ \{\lvert c_k\oplus u_k,v_k\oplus u_k,c_{k+1}\rangle\}.
```

The displayed outputs, framed by the untouched wires, give exactly $`F_{k+1}`$.
Induction over the forward loop establishes $`F_n`$: the
`majWord ⊗ xorN ⊗ carryAt` assertion in the two chain contracts. This explicitly
supplies their shared intermediate assertion.

### 2. Reverse-loop invariant

Let $`R_k`$ describe the state after cleanup has processed positions
$`n-1,n-2,\ldots,k`$:

| Wires | Assertion in $`R_k`$ |
|---|---|
| Remaining positions $`0\le i\lt k`$ | $`A_i=c_i\oplus u_i`$, $`B_i=v_i\oplus u_i`$ |
| Boundary wire | $`A_k=c_k`$ |
| Cleaned positions $`k\le i\lt n`$ | $`B_i=s_i`$, $`A_{i+1}=u_i`$ |

Before cleanup, $`R_n=F_n`$. In $`R_{k+1}`$, the next cell sees
$`(c_k\oplus u_k,v_k\oplus u_k,c_{k+1})`$. In wire order
$`(A_k,B_k,A_{k+1})`$, the local UMA identity gives:

```math
\{\lvert c_k\oplus u_k,v_k\oplus u_k,c_{k+1}\rangle\}\ \mathrm{UMA}(A_k,B_k,A_{k+1})\ \{\lvert c_k,s_k,u_k\rangle\}.
```

It restores $`A_k=c_k`$, writes $`B_k=s_k`$, and restores
$`A_{k+1}=u_k`$. Higher cleaned wires and lower pending wires are unchanged,
which supplies exactly $`R_k`$. Descending induction reaches $`R_0`$: the extra
wire is $`c_0=0`$, every input bit $`u_i`$ is restored, and the target contains
the sum bits $`s_i`$.

### 3. Arithmetic consequence and composition

Multiply the bit identity by $`2^i`$ and sum over all bit positions. The internal
carry terms cancel, leaving:

```math
u+v+c_0=\sum_{i=0}^{n-1}2^is_i+2^nc_n.
```

Since $`c_0=0`$ and the $`s_i`$ are bits, their packed value is
$`(u+v)\bmod2^n`$. The **Consequence** rule rewrites the target in the cleanup
postcondition using this equality.

Here are the two complete premises of the **Seq** rule. Write
$`E=(A_0,\ldots,A_{n-1})`$ for the even-wire band holding `majWord`:

```math
\{\lvert0\rangle_{A_0}\lvert v\rangle_V\lvert u\rangle_U\}\ \mathrm{ccMajChain}\ \{\lvert\mathrm{majWord}(n,u,v,0)\rangle_E\lvert\mathrm{xorN}(n,u,v)\rangle_V\lvert c_n\rangle_{A_n}\}.
```

```math
\{\lvert\mathrm{majWord}(n,u,v,0)\rangle_E\lvert\mathrm{xorN}(n,u,v)\rangle_V\lvert c_n\rangle_{A_n}\}\ \mathrm{ccUmaChainRev}\ \{\lvert0\rangle_{A_0}\lvert(u+v)\bmod2^n\rangle_V\lvert u\rangle_U\}.
```

The first postcondition is exactly the second precondition. Applying **Seq** to
the two source calls, then using the definition of `ccAdder`, gives:

```math
\{\lvert0\rangle_{A_0}\lvert v\rangle_V\lvert u\rangle_U\}\ \mathrm{ccAdder}(n,\mathrm{base})\ \{\lvert0\rangle_{A_0}\lvert(u+v)\bmod2^n\rangle_V\lvert u\rangle_U\}.
```

Disjoint spectator wires obey the frame rule: none of these gates changes them.
The proof uses the declared register bounds, bit bounds, cell identities and loop
orders; it does not assume that testing a few inputs proves the general case.

### 4. Coherent quantum inputs

CX and CCX are basis permutations with coefficient $`+1`$. The gate-level proof
therefore establishes exact basis-state equalities, with no input-dependent
phase. By linearity, for any normalized amplitudes $`\alpha_{u,v}`$:

```math
\sum_{u,v}\alpha_{u,v}\lvert0\rangle\lvert v\rangle\lvert u\rangle\ \longmapsto\ \sum_{u,v}\alpha_{u,v}\lvert0\rangle\lvert(u+v)\bmod2^n\rangle\lvert u\rangle.
```

Both sums range over the $`n`$-bit inputs. For example, with target $`3`$ and
preserved input $`(\lvert0\rangle+\lvert2\rangle)/\sqrt2`$ at width three:

```math
\lvert0\rangle\lvert3\rangle\frac{\lvert0\rangle+\lvert2\rangle}{\sqrt2}\ \longmapsto\ \frac{\lvert0\rangle\lvert3\rangle\lvert0\rangle+\lvert0\rangle\lvert5\rangle\lvert2\rangle}{\sqrt2}.
```

The data registers can become entangled, as addition requires. The extra carry
wire factors out as $`\lvert0\rangle`$ and holds no leftover information. The same
argument works when the inputs are entangled with an untouched external register.

## Resource derivation

Each MAJ and each UMA contains one CCX and two CX gates. If $`K(n)`$ counts either
chain's gates as `(Toffoli, explicit Clifford, operations)`, then:

```math
K(0)=(0,0,0),\qquad K(n+1)=K(n)+(1,2,3),\qquad K(n)=(n,2n,3n).
```

Adding the two chains gives $`2n`$ Toffoli, $`4n`$ explicit CX, and $`6n`$
source operations. The source cost convention charges seven T gates per CCX,
so $`T(n)=7(2n)=14n`$. This T charge is a decomposition cost; it is not an
additional $`14n`$ source instructions. `clifford` here counts the explicit CX
gates, not the internal Clifford gates of a chosen Toffoli decomposition.

| Source metric | General $`n`$ | Two bits | Three bits |
|---|---|---|---|
| Toffoli | $`2n`$ | 4 | 6 |
| T charge | $`14n`$ | 28 | 42 |
| Explicit Clifford gates | $`4n`$ | 8 | 12 |
| Rotations; measurements | 0; 0 | 0; 0 | 0; 0 |
| Primitive operations | $`6n`$ | 12 | 18 |
| Occupied logical wires | $`2n+1`$ | 5 | 7 |
| Unit-gate circuit depth | $`5n+1`$ | 11 | 16 |
| Toffoli layers in this ordering | $`2n`$ | 4 | 6 |

For the depth calculation, each primitive takes one layer, gates on disjoint
wires may overlap, and the order of gates touching each wire is preserved. In
the forward chain, all first gates `CX(A[i+1],B[i])` act on disjoint wire pairs
and can occupy layer one. The remaining CX and CCX of stage $`i`$ occupy layers
$`2i+2`$ and $`2i+3`$. Thus forward depth is $`2n+1`$. Each descending UMA
uses three successive layers and hands its carry to the next stage, giving
reverse depth $`3n`$ and combined depth $`5n+1`$. The allocated wire interval
contains exactly $`2n+1`$ wires; cells reuse it rather than allocating new carries.

These are costs of the displayed, unoptimized source circuit. For example,
steps 9 and 10 in the three-bit trace are identical adjacent CCX gates and could
cancel. The $`14n`$ count does not assert a minimal T cost or that a particular
compiler has performed this optimization. Logical gate layers also do not give
fault-tolerant runtime in nanoseconds.

**Formal scope.** The parsed-source resource proof checks `toffoli`, `t`,
`clifford`, `rot`, and `meas`. Its `specCostOK` predicate does not constrain
`depth`, `toffdepth`, `width`, `ops`, or `qubits`; merely reading those fields
does not prove them. The depth, operation and wire calculations above are
explicit mathematical derivations. Physical space and time require the later
machine model, schedule and VM resource checks.

## Compiled measurement resources

The saved [PPM library](cuccaro.qppm) expands each MAJ and UMA into prepared
resources, Pauli-product measurements and frame corrections. Counting the body
of either compiled cell gives 50 measurement commands, 50 frame commands and
seven T-state preparations. There are `n` cells of each kind, so the adder's
printed PPM resource column is:

```python
resource   { meas: 100·n, frame: 100·n, magicT: 14·n, synthEps: 0 }
```

| PPM resource | Calculation | Three-bit example |
|---|---|---:|
| Measurement commands | `n × 50 + n × 50` | 300 |
| Frame commands | `n × 50 + n × 50` | 300 |
| T states | `n × 7 + n × 7` | 42 |
| Rotation-synthesis error | No approximate rotation synthesis | 0 |

These counts include commands inside conditional correction bodies. They count
the printed implementations, not an assertion that every conditional correction
executes on every measurement branch. The source has no measurements, whereas
its PPM implementation uses measurements internally to implement the gates.
Likewise, zero synthesis error does not assert zero logical hardware error.

This calculation explains the compiled resource fields. Certifying the entire
compiled adder additionally needs the measurement-channel correctness and clean
workspace conditions; physical cost further needs code selection, machine
latencies, factories and a valid schedule. The source proofs below do not by
themselves discharge those later obligations.

## Source binding and compiled artifacts

The existing proof endpoints connect the mathematics to the authored file:

| Evidence | Established connection |
|---|---|
| [Adder correctness](../../Arithmetic/Cuccaro/CuccaroAdderCorrectness.lean), `cuccaro_adder_correct_full` | Addition modulo $`2^n`$, input restoration, zero carry, and valid gate addresses |
| [Source-to-semantics proof](../../Arithmetic/Corpus/CorpusArithCuccaro.lean), `ccAdder_lower_G` and `ccAdder_meets_its_spec` | The parsed `ccAdder` body lowers to that circuit, and its parsed specification is satisfied |
| [Source resource proof](../../Arithmetic/Corpus/CorpusArithResourceCuccaroChain.lean), `ccAdder_cost` and `ccAdder_specCostOK` | The parsed body has the five gate-count costs shown above, matching its source resource fields |

These are source-level semantic and resource results. The saved compiled stages
have a separate, narrower scope:

| Stage | Content in this example |
|---|---|
| [`.prog`](../../Arithmetic/Cuccaro/cuccaro.prog) | Arithmetic gadget library; no executable program entry point |
| [`.qppm`](cuccaro.qppm) | Compiled library with no program entry point |
| [`.qec`](cuccaro.qec) | Encoded library; R1 represents the absent entry point as an empty program |
| [`.sysprog`](cuccaro.sysprog) | 25 system gadget definitions and a final `program[...]` body containing `skip` |

The saved system artifact has a structural `resource` census, but currently lacks
the complete peak-qubit, runtime and service-profile contracts required by the
strict system-spec checker. An empty program does not execute `ccAdder`, and
neither its census nor its machine declaration certifies a running adder's
physical resource usage.

The existing [compiler regression](../../../compiler/test/program_completeness.ml)
loads this library and machine, supplies an **in-memory** `ccAdder(2,0)` entry
point on five logical data wires, and checks that the call, compiled adder body,
and nonzero symbolic span survive. That checks retention through compilation;
it does not turn these saved library artifacts into a complete VM certificate.

## Reproduce the checks

From the repository root, after installing the toolchains described in the
[main README](../../../README.md), the relevant proof modules can be rechecked
directly. Direct elaboration re-reads their source-bound declarations rather than
treating a cached proof module as evidence of a fresh `.prog` read.

```powershell
lake env lean FormalRV/Arithmetic/Corpus/CorpusArithCuccaro.lean
lake env lean FormalRV/Arithmetic/Corpus/CorpusArithResourceCuccaroChain.lean
```

Dependencies must already be built. Both commands were freshly run successfully
for this documentation update. The tables above can also be checked without
compiling Lean by following the XOR rules.

The existing compiler retention regression accepts this folder as its target.
The Cuccaro compilation was not rerun to completion for this documentation update:

```powershell
Push-Location compiler
dune exec test/program_completeness.exe -- ../FormalRV/Examples/Cuccaro
Pop-Location
```

Audit the saved system contracts separately:

```powershell
python -X utf8 scripts/artifact_checks/check_sysprog_specs.py --root FormalRV/Examples/Cuccaro
python -m ftq_vm.sysprog FormalRV/Examples/Cuccaro/cuccaro.sysprog --json
```

The contract audit currently **fails**: the program and all 25 gadgets lack
`peak_qubits_max` and `runtime_ns_max`, and the gadget service profiles are
incomplete. The VM rejects the saved library with `MISSING_SPEC`, because it has
no `spec program`. These are reproducible limitations of the saved system
artifact, independent of the proved source-level addition and gate counts.
