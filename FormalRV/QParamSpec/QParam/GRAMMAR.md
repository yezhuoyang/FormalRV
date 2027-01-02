# The `.prog` language

This is the reference for `.prog`, the source language of FormalRV: programs of gates, measurements and
gadget calls, each with a specification of what it does and what it costs. The lower stages (`.qppm`, `.qec`,
`.sysprog`) are described in [QParamPPM](../../QParamPPM/README.md), [QParamQEC](../../QParamQEC/README.md) and
[QParamSys](../../QParamSys/README.md).

A complete program, [MeasureReset](../../Examples/MeasureReset/README.md):

```
code surface d=3

program reset[q: 1, c: 1]:
  measure 0 ↦ c[0]
  when c[0]:
    X(0)

spec reset:
  ∀ b < 2 .
  requires 1 ≤ dim
  assumes {{ |b⟩_q[0] }}
  ensures {{ |0⟩_q[0] ∧ c[0] = b }}
  outcomes Pr[c[0] = b] = 1
  resource { toffoli: 0, t: 0, clifford: 1, rot: 0, meas: 1, depth: 2, toffdepth: 0, ops: 2, qubits: 1 }
```

## Principles

1. **A specification can be read without Lean.** It names no Lean declaration, and every function it uses is
   defined in the file.
2. **A specification states what is true of the program**, not what has been proved about it.
3. **One symbol, one meaning.** Precedence and associativity are fixed (§3), and there is one spelling per
   symbol: `≤`, never `<=`.
4. **Nothing is said twice.** A fact declared in a unit's header, or implied by another line, is not repeated.

Sections 1–8 define the specification language, section 9 the programs. `#` starts a comment that runs to the end
of the line; the program files of this repository contain none.

---

## §1 Numbers

`ℕ ⊆ ℤ ⊆ ℝ ⊆ ℂ`, and every operator is **exact**: subtraction is not truncated at zero and division does not
round. Where rounding or truncation is meant, it is written.

| Symbol | Meaning | Result |
|---|---|---|
| `+` `-` `*` | ring operations; `-` is true subtraction | widest of the arguments |
| `-e` | negation | as `e` |
| `/` | exact division | ℝ or ℂ |
| `//` | floor division, `⌊a/b⌋`; 0 when `b = 0` | ℤ |
| `%` | the remainder `r` with `0 ≤ r < abs(b)` and `b` dividing `a - r`; 0 when `b = 0` | ℤ |
| `^` | power | widest of the arguments |
| `>>` | `a >> k` is `a // 2^k` | ℤ |
| `max(a, b)` `min(a, b)` | larger, smaller; `max(0, e)` where truncation at zero is meant | as the arguments |
| `sqrt e` `log2 e` `exp e` `sin e` `cos e` `pi` | real functions | ℝ |
| `isqrt e` `ilog2 e` `floor e` | integer functions; `isqrt` is not `sqrt`, `ilog2` is not `log2` | ℤ |
| `ω(k, N)` | `exp(2πi·k/N)` | ℂ |
| `ι` | the imaginary unit; `i` is an ordinary name | ℂ |

Reading bit `k` of `e` is not built in. A file that needs it declares `define bit(e, k) = (e >> k) % 2`.

A record band read as a number is also an expression: `c[lo, hi)`, `c[lo, hi : s)` and `c[e]` have the value of the
recorded bits, least significant first (§6).

## §2 Logic

| Symbol | Meaning |
|---|---|
| `=` `≠` `<` `≤` `>` `≥` | comparisons |
| `¬` `∧` `∨` `→` `↔` | negation, conjunction, disjunction, implication, equivalence |
| `⊕` | exclusive or of numbers that are `0` or `1` |
| `∀ v < e . P` `∃ v < e . P` | bounded quantifiers |
| `∀α . P` | quantifier over an amplitude family (§4) |
| `Σ v < e . e'` `Π v < e . e'` | bounded sum and product |

## §3 Precedence, tightest first

| Level | Operators | Associativity | Sort |
|---:|---|---|---|
| 1 | `f(…)`, `T[…]`, `(…)`, `\|…⟩_band` | | |
| 2 | `^` | right | number |
| 3 | unary `-` | | number |
| 4 | `*` `/` `//` `%` | left | number |
| 5 | `+` `-` | left | number |
| 6 | `>>` | left | number |
| 7 | `⊕` | left | number |
| 8 | `⊗` | left | state |
| 9 | `=` `≠` `<` `≤` `>` `≥` | none | number → proposition |
| 10 | `¬` | | proposition |
| 11 | `∧` | **right** | proposition |
| 12 | `∨` | **right** | proposition |
| 13 | `→` | right | proposition |
| 14 | `↔` | none | proposition |
| 15 | `if e then e else e`, and the bodies of `∀` `∃` `Σ` `Π` | extend as far right as possible | |

- Arithmetic binds tighter than comparison, and comparison tighter than logic: `a ⊕ b = c` is `(a ⊕ b) = c`, and
  `¬ x = y` is `¬(x = y)`.
- `∧` associates to the right, so a precondition with five clauses is `P₁ ∧ (P₂ ∧ (P₃ ∧ (P₄ ∧ P₅)))`. Lean proofs
  take it apart as `⟨h₁, h₂, h₃, h₄, h₅⟩`.
- The condition of an `if` is one comparison. Inside a `resource` line an `if` is parenthesised:
  `t: (if k = 0 then 2 else 0)`.
- A scalar times a state is written with `*` and the scalar on the left. Because `*` binds tighter than `⊗`,
  `a * |x⟩ ⊗ |y⟩` is `(a * |x⟩) ⊗ |y⟩`, which has the same value as `a * (|x⟩ ⊗ |y⟩)`.
- `.` only separates a binder from its body.

## §4 Names

```
params  n, a, rec              numbers
arrays  T                      families of numbers, read as T[e]
amps    α, β                   amplitude families, functions from ℕ to ℂ
define  f(…) = e               functions (§5)
```

- Every name is declared. A name that is not is an error.
- The names of a `params` line stand on that line. There may be several `params` lines.
- `dim`, the number of wires of the device, is always in scope and is not declared. Every wire index and every
  wire of a band lies below it.
- `q`, `c`, `t` and `ctrl` are reserved. Names that begin with `!`, `#`, `rv_` or `__` belong to the compiler.
- An amplitude family is not assumed to be normalised. A specification for all `α` therefore also covers `α = 0`,
  where it says nothing.

What binds a name, and where:

| Binder | Scope |
|---|---|
| `params`, `arrays`, `amps` | the file |
| `define f(x, …)` | the body of that function |
| the formals of `gadget g[…](x, …)` | the body of the gadget and its `spec`; a formal hides a parameter of the same name |
| `for lo ≤ v < hi:` | the body of the loop, never a `spec` |
| `∀ v < e .` and `∀α .` at the head of a `spec` | every line of that `spec` |

The names of units are unique in a file and across the files it uses (§9.6).

## §5 Functions

```
define f(x, …)     = e
define f(0, …)     = e          recursion: the value at 0 …
define f(k+1, …)   = e          … and at k+1
define f(n, α)(x)  = e          a function that returns an amplitude family
```

Functions are total: recursion is on one argument, from `k+1` to `k`, and a function calls only those defined above
it. A body is a number or a proposition.

```
define popCountBelow(n, a) = Σ i < n . bit(a, i)
define carryIdx(i)         = 3*i + 2
define lt(x, c)            = if x < c then 1 else 0
define Order(a, r, N)      = 0 < r ∧ a^r % N = 1 ∧ ∀ s < r . 0 < s → a^s % N ≠ 1
define djF(0, a, x)        = 0
define djF(k+1, a, x)      = (bit(a, k) * bit(x, k)) ⊕ djF(k, a, x)
```

A function with a mistake still gives a specification that reads well and is wrong. Where a Lean function of the
same meaning exists, a theorem that the two agree is worth its few lines.

## §6 States

```
band    ::= q[lo, hi)  |  q[lo, hi : s)  |  q[e]  |  q[map k < n . e]
writer  ::= |e⟩_band  |  |0⟩_band  |  |1⟩_band  |  |+⟩_band  |  |−⟩_band  |  writer ⊗ writer
ket     ::= writer  |  e * ket  |  ket + ket  |  Σ v < e . ket  |  ⊗ v < e . ket  |  α(e)
state   ::= {{ ket }}  |  {{ ket ∧ c[…] = e ∧ … }}
```

**Bands.** `q[lo, hi)` is the wires `lo, …, hi-1`; `q[lo, hi : s)` is every `s`-th of them, `lo, lo+s, … < hi`;
`q[e]` is one wire. `q[map k < n . e]` is the wires `e` at `k = 0, …, n-1`, in that order. A mapped band assumes
nothing about its wires: a specification that needs them distinct or in range says so in `requires`. Records take
the same four forms with `c`.

**Bit order.** The first wire of a band holds the least significant bit: in `|x⟩_q[lo, hi : s)`, bit `j` of `x` is on
wire `lo + s*j`. The same holds for records.

**Writers.** `|e⟩_band` is the basis state of the number `e`. `|+⟩_q[k]` is `Σ b < 2 . (1 / sqrt 2) * |b⟩_q[k]` and
`|−⟩_q[k]` is `Σ b < 2 . ((-1)^b / sqrt 2) * |b⟩_q[k]`.

**Products.** `⊗` joins writers on disjoint bands. Two superpositions are not joined by `⊗`; they are written as one
double sum. `⊗ v < e . ket` is the product over `v = 0, …, e-1`, for a register made of a symbolic number of segments;
the product over nothing leaves the state alone.

**Records.** A record is not a quantum state, so `|x⟩_c[…]` is an error. A record that the state fixes is a conjunct,
`{{ |0⟩_q[0] ∧ c[0] = b }}`. A record written earlier belongs in `requires`, a measurement outcome in `outcomes`.

**Unnamed wires.** A state says nothing about a wire it does not name. Factors such as `1 / sqrt(2^n)` are written
where they matter; normalisation is not assumed.

## §7 Specifications

```
spec <unit>:
  ∀ v < e . ∀α . …             binders for the whole block (optional)
  requires   proposition        parameters, and records written earlier
  assumes    state              the quantum state before (optional)
  ensures    state              the quantum state after (optional)
  given      c[…] = e           restricts `ensures` to one outcome (optional)
  outcomes   claims | none      the measurement outcomes (optional)
  resource   { key: e, … }      the cost (optional)
```

A line may continue on the next one; the next keyword ends it. Only `requires` is mandatory. A line that is left out
claims nothing.

**`requires`** speaks about parameters and about records that an earlier unit has written (`c[…] = m`). It does not
speak about qubits; `assumes` does.

**`assumes` and `ensures`** are states (§6), with the same bound variables:

```
spec hLayerCollapsed:
  ∀ v < 2 .
    requires   0 < n ∧ base < dim
    assumes    {{ |v⟩_q[base] }}
    ensures    {{ Σ b < 2 . hIter(n, v, b) * |b⟩_q[base] }}
```

- An ancilla that is returned clean is a factor of `ensures`: `… ⊗ |0⟩_q[2, 3*n : 3)`.
- Independence from the outcomes is expressed by not mentioning them.
- A fact about the computed value goes inside the ket: `|f(x)⟩_q[…]`, not `|y⟩_q[…]` with `y = f(x)` beside it.
- `ensures {{ … }} within ||.|| <= E` allows an error of `E` in trace norm. `assumes` is always exact.

**`given c[…] = m`** follows `ensures` directly. It makes `ensures` a statement about the branch in which the record
band holds `m`, and also says that the state after the unit is a mixture of these branches: `ρ = Σ_m P_m ρ P_m†`. The
branch is not renormalised. A branch of weight `p` is written with the factor `sqrt(p)` in its ket. `ensures` must be
exact when `given` is present, and `outcomes` still describes all outcomes together.

**`outcomes`** is a conjunction of claims `Pr[event] ⋈ e`, where `⋈` is a comparison and the event is `c[…] = e` or a
proposition about records. A compound event stands in parentheses: `Pr[(c[0] = 0 ∨ c[1] = 0)] ≥ 1/2`.

**`resource`** gives numbers, one per key:

| Key | Meaning | Checked in Lean against |
|---|---|---|
| `toffoli` `clifford` `rot` `meas` | gates by class, at the prices of §9.4 | `Circ.cost?` |
| `t` | T gates: 7 per Toffoli and one per `Rz(q, 2)` | `Circ.cost?` |
| `depth` | layers, when every operation runs as early as its wires allow | `circDepth` |
| `toffdepth` | the same, counting only layers that hold a Toffoli | `toffoliDepth` |
| `width` | the most operations in one layer | not checked |
| `ops` | number of operations | not checked |
| `qubits` | how many distinct wires are used; the header gives the extent, which can be larger | not checked |

A value is **exact**, not a bound, and counts the circuit after loops are unrolled and calls are expanded. Lean has no
function for the last three keys, so no theorem covers them, and `specSat`, which asks for every line of a block,
refuses a block that carries one. `toffoli`, `t`, `clifford`, `rot` and `meas` are written even when they are `0`; the
other keys may be left out.

## §8 What a proof of a specification shows

A specification can be true for the wrong reason. A proof of it therefore also settles these questions:

1. `requires` can be satisfied, by exhibiting a point.
2. Every clause of `requires` is needed.
3. The program compiles and does at least one operation.
4. The terms of a `Σ` over a band are distinct states.
5. At every call, the caller's `requires` implies the callee's, at the actual arguments and placement.
6. Every wire that the body touches is mentioned in `ensures`. A touched wire that is not mentioned is a forgotten
   ancilla.
7. Every record that `outcomes` reads is written, and no slot is written twice.
8. Every variable bound by `∀` occurs in `assumes` or `requires`. Otherwise the block asserts its postcondition for
   all values at once.
9. No clause is a closed identity such as `x = x`.

These are obligations on the proof. The compiler checks what §9.7 lists.

## §9 Programs

### §9.1 Units

```
gadget  <name>[q: W, c: K](x, …):     statements
program <name>[q: W, c: K]:           statements
```

`q: W` declares the wires `0, …, W-1`, and `c: K` the record slots `0, …, K-1`; `c: K` is left out by a unit that
writes no records. A gadget has formals; a program has none and is what the compiler compiles. Blocks are given by
indentation with spaces, as in Python, and a `#` begins a comment. `spec <name>:` is the specification of the unit of
that name.

### §9.2 Statements

```
GATE(e, …)                         a gate (§9.4)
<gadget>(e, …) @ <map>(e, …)       a call, with its placement (§9.5)
uncompute <gadget>(e, …) @ …       the inverse of a gadget that does not measure
measure e ↦ c[k]                   measure wire e in the Z basis, record the outcome in slot k
for lo ≤ v < hi:                   v = lo, …, hi-1; nothing when hi ≤ lo
for hi > v ≥ 0:                    v = hi-1, …, 0
if P:  …  else:                    a choice made at compile time
ctrl e:                            every gate of the block, controlled on wire e
when c[k]:                         the block, where slot k holds 1
when ⊕ v < n . (c[e] ∧ P):         one gate, where an odd number of the selected slots hold 1
```

- The placement of a call is mandatory. The identity is written `@ id()`, with `map id()(i) = i` declared.
- The condition `P` of an `if` depends on parameters, formals and loop variables, which are known once loops are
  unrolled. It compares two numbers (`=`, `≠`, `<`, `≤`, `>`, `≥`) or reads a bit, `(e >> k) % 2 = 1` or
  `(e >> k) % 2 = 0`, and may have `not` before it.
- Under `when ⊕ v < n . (c[e] ∧ P):` stands a single `X`, `Z`, `CX` or `CZ`. `P` selects the slots; it has the form
  of an `if` condition that is not negated, and reads no record.
- A block under `ctrl` contains no measurement and no `when`, and does not use the control wire. It may contain calls
  and other `ctrl` blocks. The compiler takes scratch wires for them where it needs any, above the wires of the program,
  and gives them back in `|0⟩`.
- A loop variable may have the name of a formal, a parameter or an outer loop variable, which it hides in its block.
- `for lo ≤ v < hi headfirst:` has the same meaning as the plain loop. It groups the rounds from the first one on,
  which some proofs and passes need.

### §9.3 Indices

Wires, slots, bounds and arguments are expressions over parameters, arrays, formals and loop variables, with `+`, `-`,
`*`, `//`, `%`, `^`, `max`, `min` and `if x < y then … else …`. They are natural numbers: here, unlike in a
specification, `-` stops at zero. A `define` is not allowed in a program: a circuit is explicit, and values that need
computing belong in the specification.

### §9.4 Gates

| Gate | Action on basis states | Price |
|---|---|---|
| `X(q)` | `\|b⟩ ↦ \|b ⊕ 1⟩` | `clifford: 1` |
| `Z(q)` | `\|b⟩ ↦ (-1)^b \|b⟩` | `clifford: 1` |
| `H(q)` | `\|b⟩ ↦ Σ b' < 2 . ((-1)^(b·b') / sqrt 2) \|b'⟩` | `clifford: 1` |
| `CX(c, t)` | `\|u, v⟩ ↦ \|u, v ⊕ u⟩`; the control comes first | `clifford: 1` |
| `CZ(a, b)` | `\|u, v⟩ ↦ (-1)^(u·v) \|u, v⟩` | `clifford: 3`, as `H · CX · H` |
| `CCX(c₁, c₂, t)` | `\|u, v, w⟩ ↦ \|u, v, w ⊕ (u·v)⟩`; the target comes last | `toffoli: 1, t: 7` |
| `Rz(q, j)` | `\|b⟩ ↦ ω(-b, 2^(j+1)) \|b⟩` | `clifford: 1` for `j ≤ 1`, `t: 1` for `j = 2`, `rot: 1` for `j ≥ 3` |

The wires of one gate are distinct. The second argument of `Rz` is an index, not an angle, and the phase is negative:
`Rz(q, 0)` is `Z`, `Rz(q, 1)` is `S†`, `Rz(q, 2)` is `T†`.

A controlled rotation is made of two `CX` and three rotations at the next index:

```
ctrl a:  Rz(b, j)    =    Rz(a, j+1) · Rz(b, j+1) · CX(a, b) · Rz(b, j+1)† · CX(a, b)
```

For `j ≥ 1` its price is `clifford: 2` and twice the price of `Rz(b, j+1)`; the rotation on the control wire is not
counted.

### §9.5 Placements

```
map <name>(p, …)(i) = e           wire i of the callee is wire e of the caller
map <name>(p, …) = [e₀, e₁, …]    the same as a table
```

A placement is injective on the callee's wires, and its image lies inside the caller's band. It moves wires only;
record slots are passed through (§9.6).

### §9.6 Records and files

- The slots of a program start at `0`. Its `c[j]` with `q: W` is kept at position `W + j`, just above the wires, so a
  program needs `W + K ≤ dim`.
- A gadget that uses records takes their base as a formal, `measure e ↦ c[cb + i]`, and the caller passes it. This is
  also how one gadget reads what another has written.
- A slot is written by one measurement. The slots of a unit may be written in any order.

```
use <file>                      before every declaration; relative to this file, else to the repository
code surface d=3                the code family and distance to compile for
witness n=4, a=5                values of the parameters at which the compiler's checks are evaluated
machine { … }                   the hardware
```

The hardware declaration is described in [MachineSpectable](../../../MachineSpectable.md).

`use` brings the functions and gadgets of another file into scope. A name declared in two files in scope is an error.

### §9.7 What is refused

The compiler refuses a program with

- a name, an array or a map that is not declared;
- a gate or a control with two equal wires, a wrong number of arguments, or a call of an unknown gadget;
- a call without a placement, a unit or a block without statements, or a second `program`;
- a loop variable in its own lower bound;
- two gadgets of the same name, two formals of the same name, or a name reserved for the compiler;
- a formal that hides a parameter which a gadget called there reads;
- the code `surface` with a distance below 2;
- a gadget with a record in a fixed slot, `c[0]`, with two record bases, or with records that are not all relative to
  its base;
- a wire or a record slot that is outside the declared `q: W` or `c: K` at every size;
- a record slot written twice, in sequence or by a loop whose variable it does not depend on;
- a measurement or a `when` under `ctrl`, or `uncompute` of a gadget that measures;
- a table that places a gadget and does not have one entry for each of its wires;
- a gadget that calls itself under a `ctrl`, or at a placement that is not a shift.

The message names the file and the line.

Two wires that are equal only for some parameters are not refused. The compiler reports that they must differ, and
`requires` has to imply it. The same holds for a wire that is outside its register only for some parameters, which the
compiler does not report.

Lean's reader refuses one thing more: `uncompute` of a gadget that contains an `Rz`, because the inverse of an `Rz` is
not a gate of its circuits.

The compiler does not judge specifications. The Lean reader does, and refuses one without `requires`, a ket on records,
an approximate `assumes`, a `given` that does not follow an exact `ensures`, an unknown line or resource key, and the
spellings `<=`, `>=`, `!=`, `->` and `•` for the symbols of §1 and §2.
