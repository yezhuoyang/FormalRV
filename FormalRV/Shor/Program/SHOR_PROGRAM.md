# The order-finding program and its gadget library

`shorProgram` is Shor's order-finding algorithm written as a parametric circuit: `m` is the width of the
exponent register, `bits` the width of the data register, `N` the modulus, `a` the base and `ainv` its inverse
modulo `N`. This document shows the program and its gadgets in readable form. The definitions are in
[ShorFull.lean](ShorFull.lean) and [Gadgets.lean](Gadgets.lean). This text is written by hand from them; if
they differ, the Lean files are right. The specification of the program is
[SPECS_SHOR.md](../../QParam/SPECS_SHOR.md).

## The program

```
npar_H(m)
for j in 0 ..< m do
  controlled by qubit j:
    at offset m:
      modMulMCP(bits, N, a^(2^(m-1-j)) mod N, ainv^(2^(m-1-j)) mod N)
QFTinv(m)
measure_phase(m)
```

`npar_H`, `QFTinv` and `measure_phase` are named unitaries (`prim`), not circuits. The arithmetic is defined
down to the gates `X`, `CX` and `CCX`. `shorProgramExpanded` is the program with every call replaced by its
body.

The exponent of trip `j` is `2^(m-1-j)`, because wire 0 of the exponent register is the most significant bit
of the measured phase. The definition `QPE_var_lsb` of phase estimation has the same order.

## Register layout

| Wires | Content |
|---|---|
| `[0, m)` | exponent register |
| `[m, m+bits)` | data register |
| `off + 1`, with `off = m + bits` | comparison flag |
| `off + 2 + 2i + 1`, for `i < bits` | bit `i` of the accumulator (the target of the adder) |
| `off + 2` and `off + 2 + 2i + 2` | carry input and the register that holds the added constant |
| `off + 2 + 2·bits + 1 + i` | bit `i` of the multiplier register |

A gadget is written at its natural position and placed by `embed`, so the offsets inside the library start at
0.

## The gadget library

`shorGadgets` contains each gadget once. A gadget calls only gadgets above it.

```
gadget MAJ(a, b, c)   -- majority
  CX(c, b)
  CX(c, a)
  CCX(a, b, c)

gadget UMA(a, b, c)   -- unmajority and add
  CCX(a, b, c)
  CX(c, a)
  CX(a, b)

gadget MAJinv(a, b, c)   -- inverse majority
  CCX(a, b, c)
  CX(c, a)
  CX(c, b)

gadget majChain(n, q)   -- MAJ on the triple at q+2k, ascending
  for k in 0 ..< n do
    MAJ(a=q+2·k, b=q+2·k+1, c=q+2·k+2)

gadget majChainInv(n, q)   -- MAJinv on the triple at q+2k, descending k
  for k = n-1 down to 0 do
    MAJinv(a=q+2·k, b=q+2·k+1, c=q+2·k+2)

gadget umaChainRev(n, q)   -- UMA on the triple at q+2k, descending k
  for k = n-1 down to 0 do
    UMA(a=q+2·k, b=q+2·k+1, c=q+2·k+2)

gadget adder(n, q)   -- n-bit Cuccaro ripple-carry adder at q
  majChain(n=n, q=q)
  umaChainRev(n=n, q=q)

gadget prepConst(bits, q, c)   -- write constant c into the read register
  for b in 0 ..< bits do
    if bit b of c:
      X(q+2·b+2)

gadget prepMasked(bits, q, c, flag)   -- write c, masked by flag
  for b in 0 ..< bits do
    if bit b of c:
      CX(flag, q+2·b+2)

gadget addConst(bits, q, c)   -- target += c  (mod 2^bits)
  prepConst(bits=bits, q=q, c=c)
  adder(n=bits, q=q)
  prepConst(bits=bits, q=q, c=c)

gadget condAdd(bits, q, c, flag)   -- target += c iff flag
  prepMasked(bits=bits, q=q, c=c, flag=flag)
  adder(n=bits, q=q)
  prepMasked(bits=bits, q=q, c=c, flag=flag)

gadget condSub(bits, q, N, flag)   -- target -= N iff flag (two's complement)
  condAdd(bits=bits, q=q, c=2^(bits)-N, flag=flag)

gadget compareConst(bits, q, N, flag)   -- flag ^= carry(target + 2^bits - N)
  prepConst(bits=bits, q=q, c=2^(bits)-N)
  majChain(n=bits, q=q)
  CX(q+2·bits, flag)
  majChainInv(n=bits, q=q)
  prepConst(bits=bits, q=q, c=2^(bits)-N)

gadget ctrlCompare(bits, q, c, ctrl, flag)   -- compareConst, masked by ctrl
  prepMasked(bits=bits, q=q, c=2^(bits)-c, flag=ctrl)
  majChain(n=bits, q=q)
  CX(q+2·bits, flag)
  majChainInv(n=bits, q=q)
  prepMasked(bits=bits, q=q, c=2^(bits)-c, flag=ctrl)

gadget cAddModN(bits, q, N, c, ctrl, flag)   -- target += c mod N iff ctrl
  unless c = 0:
    condAdd(bits=bits, q=q, c=c, flag=ctrl)
    compareConst(bits=bits, q=q, N=N, flag=flag)
    condSub(bits=bits, q=q, N=N, flag=flag)
    ctrlCompare(bits=bits, q=q, c=c, ctrl=ctrl, flag=flag)
    CX(ctrl, flag)

gadget qubitSwap(a, b)   -- SWAP via three CNOTs
  CX(a, b)
  CX(b, a)
  CX(a, b)

gadget swapAccMult(bits)   -- swap accumulator ↔ multiplier register
  for s in 0 ..< bits do
    qubitSwap(a=2+2·s+1, b=2+2·bits+1+s)

gadget revRegSwap(n, oA, oB)   -- reverse-pairing register swap
  for r in 0 ..< n do
    qubitSwap(a=oA+r, b=oB+n-1-r)

gadget encodeAdapter(bits)   -- data register ↔ multiplier register layout
  revRegSwap(n=bits, oA=0, oB=bits+2+2·bits+1)

gadget modMulConst(bits, N, a)   -- accumulator += a·x mod N  (shift-and-add over the multiplier bits)
  for w in 0 ..< bits do
    cAddModN(bits=bits, q=2, N=N, c=(a·2^(w)) mod N, ctrl=2+2·bits+1+w, flag=1)

gadget modMulInPlace(bits, N, a, ainv)   -- x ↦ a·x mod N in place: compute ; swap ; uncompute
  modMulConst(bits=bits, N=N, a=a)
  swapAccMult(bits=bits)
  modMulConst(bits=bits, N=N, a=(N-ainv) mod N)

gadget modMulMCP(bits, N, a, ainv)   -- the multiplier at the layout of the program
  encodeAdapter(bits=bits)
  at offset bits:
    modMulInPlace(bits=bits, N=N, a=a, ainv=ainv)
  encodeAdapter(bits=bits)
```

- `majChain` is a `forRangeH` loop, whose lowering associates the gates head first. The other ascending loops
  are `forRange`.
- A `for k = n-1 down to 0` loop is `forRangeDown`.
- `if bit b of c` and `unless c = 0` are resolved when the program is elaborated. They are conditions on
  classical constants.

## What is proved

| Theorem | Statement |
|---|---|
| `shorProgram_shape` | the program has the four stages shown above |
| `modMulMCP_toGate` | for all sizes, the multiplier `cModMulMCP` equals the verified gate circuit `modmult_MCP_gate` |
| `denoteU_shorPrefix` | the stages before the measurement compose to the phase-estimation circuit `QPE_var_lsb` |
| `shorProgram_succeedsU_relaxed` | one run succeeds with probability at least `κ/(log₂ N)⁴` |

The second theorem is in [Equiv.lean](../ProgramAdapters/Equiv.lean), the third in
[DenoteU.lean](../ProgramAdapters/DenoteU.lean), the last in
[VanillaRelaxed.lean](../ProgramAdapters/VanillaRelaxed.lean).

## Limits

- `cModMulMCP` is a transcription of the library gadget `modMulMCP`. That the two agree is checked by `decide`
  at 2 and 3 bits, not proved for all sizes.
- The three named unitaries have no lowering to `BaseCom`, so this program cannot be compiled. The compiled
  form of the algorithm is [Examples/Shor/Shor.prog](../../Examples/Shor/Shor.prog).
