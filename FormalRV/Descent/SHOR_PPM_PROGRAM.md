# The modular multiplier as a parametric PPM program

This document shows what the parametric compiler `Circ.toPPMSym` ([Parametric.lean](Parametric.lean)) makes of
the modular multiplier of Shor's algorithm. The source is `modMulMCP(bits, N, a, ainv)` in
[the gadget library](../Shor/Program/SHOR_PROGRAM.md). The compiler rules are in
[COMPILATION_RULES.md](COMPILATION_RULES.md). The compiler returns a Lean term of type `PPMSym`. The text
below is written by hand from the source and the rules, because the repository has no printer for this type.

## The blocks

The output has the loops, branches and offsets of the source. Each gate is replaced by a block of
Pauli-product measurements. `u = Meas P` writes the outcome of the measurement of `P` to `u`, `frame P` is a
Pauli correction without condition, and `useT[a]` puts one T state on ancilla `a`.

```
xBlock(q)
  frame X[q]

cxBlock(c, t)
  u0 = Meas Z[c] X[t] Z[a]  ;  u1 = Meas X[a]    ;  if u0 ^^ u1 == 1 then Z[c] X[t]
  v0 = Meas Z[c] Z[a+1]     ;  v1 = Meas X[a+1]  ;  if v0 ^^ v1 == 1 then Z[c]  ;  frame Z[c]
  w0 = Meas X[t] Z[a+2]     ;  w1 = Meas X[a+2]  ;  if w0 ^^ w1 == 1 then X[t]  ;  frame X[t]

hBlock(q)
  x0 = Meas Z[q] Z[a]    ;  x1 = Meas X[a]    ;  if x0 ^^ x1 == 1 then Z[q]
  y0 = Meas X[q] Z[a+1]  ;  y1 = Meas X[a+1]  ;  if y0 ^^ y1 == 1 then X[q]
  z0 = Meas Z[q] Z[a+2]  ;  z1 = Meas X[a+2]  ;  if z0 ^^ z1 == 1 then Z[q]

t8Block(P, sign)
  useT[a]
  p = Meas P Z[a]
  q = Meas (if p then Y[a] else X[a])
  if (sign is minus ? p ^^ q : q) == 1 then P

ccxBlock(x, y, t)
  hBlock(t)
  t8Block(Z[x], +)      ;  t8Block(Z[y], +)      ;  t8Block(Z[t], +)
  t8Block(Z[x]Z[y], -)  ;  t8Block(Z[x]Z[t], -)  ;  t8Block(Z[y]Z[t], -)
  t8Block(Z[x]Z[y]Z[t], +)
  hBlock(t)
```

| Block | Statements | Outcome slots | Ancillas | T states |
|---|---:|---:|---:|---:|
| `xBlock` | 1 | 0 | 0 | 0 |
| `cxBlock` | 11 | 6 | 3 | 0 |
| `hBlock` | 9 | 6 | 3 | 0 |
| `t8Block` | 4 | 2 | 1 | 1 |
| `ccxBlock` | 46 | 26 | 13 | 7 |

The parametric program contains no names for ancillas and outcome slots. `PPMSym.elab` allocates them when the
parameters have values. The seven `π/8` rotations in `ccxBlock` commute with each other.

## The program

The outer structure, with the four steps of the modular adder abbreviated:

```
ppm_program modMulMCP(bits, N, a, ainv) {
  reverseSwap
  at offset bits {
    multiply(a)
    for s in 0 ..< bits { swap(2+2·s+1, 2+2·bits+1+s) }
    multiply((N-ainv) mod N)
  }
  reverseSwap
}

reverseSwap:
  for r in 0 ..< bits { swap(r, bits+2+2·bits+1+bits-1-r) }

swap(i, j):
  cxBlock(i, j)  ;  cxBlock(j, i)  ;  cxBlock(i, j)

multiply(k):
  for w in 0 ..< bits {
    when (k·2^w) mod N = 0 { } else {
      add (k·2^w) mod N, controlled by wire 2+2·bits+1+w
      compare with N, result in wire 1
      add 2^bits-N, controlled by wire 1
      compare with (k·2^w) mod N, controlled by wire 2+2·bits+1+w, result in wire 1
      cxBlock(2+2·bits+1+w, 1)
    }
  }
```

The first step, the controlled addition of the constant `c = (k·2^w) mod N`, in full:

```
for b in 0 ..< bits { when bit b of c { cxBlock(2+2·bits+1+w, 2+2·b+2) } else { } }
for k in 0 ..< bits {
  cxBlock(2+2·k+2, 2+2·k+1)
  cxBlock(2+2·k+2, 2+2·k)
  ccxBlock(2+2·k, 2+2·k+1, 2+2·k+2)
}
for k = bits-1 down to 0 {
  ccxBlock(2+2·k, 2+2·k+1, 2+2·k+2)
  cxBlock(2+2·k+2, 2+2·k)
  cxBlock(2+2·k, 2+2·k+1)
}
for b in 0 ..< bits { when bit b of c { cxBlock(2+2·bits+1+w, 2+2·b+2) } else { } }
```

The third step is the same with the constant `2^bits-N` and the control wire 1. The two comparisons with a
number `d`, which is `N` or `(k·2^w) mod N`, work as follows:

1. The first loop writes the constant `2^bits-d`, for `N` with `xBlock`, because that comparison has no
   control.
2. The second loop runs as above. The carry is then on the wire `2+2·bits`.
3. `cxBlock(2+2·bits, 1)` copies the carry to wire 1.
4. The second loop is undone, and the first loop is repeated to erase the constant.

The source of these steps is [Shor/Program/Gadgets.lean](../Shor/Program/Gadgets.lean) (`cAddModN`). The
compiler does not reorder or remove anything.

## Size

The parametric program has the same length for all parameters. The elaborated program grows with them. For
`bits = 2`, `N = 3`, `a = ainv = 2` the program has 8 `X`, 186 `CX` and 64 `CCX` gates. With the block sizes
above this is

```
8·1 + 186·11 + 64·46 = 4998 statements,   64·7 = 448 T states.
```

A `#guard` in [PPMCompile.lean](PPMCompile.lean) checks the T count 448 on the source, and `toPPM?_magicT`
proves that the compiled program uses the same number.

## Why the text describes the compiled program

`toPPMSym_elab` proves for every parameter choice that the elaborated parametric program equals the output of
the ground compiler, and `toPPM?_denote` proves that this output acts as the source on every sequence of
measurement outcomes. `#guard` lines in Parametric.lean compare the two programs for four parameter choices.
The hand-written text itself is not checked.

## Limits

The full algorithm calls the multiplier once for each exponent qubit, under a quantum control, between a layer
of Hadamard gates and an inverse QFT. `Circ.toPPMSym` refuses the control, the Hadamard layer (`npar_H`), the
inverse QFT (`QFTinv`) and the final measurement (`measure_phase`), so this output is the multiplier alone.
[COMPILATION_RULES.md](COMPILATION_RULES.md) says how each of them is treated.
