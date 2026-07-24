# The Parametric Shor Program — full specification

*Generated from the Lean definitions by `scripts/EmitShorProgram.lean`. Do not hand-edit.*

Everything is **parametric**: `m` (phase qubits), `bits` (data width), `N` (modulus),
`a` (base), `ainv` (its inverse mod `N`). Nothing is unrolled to a concrete instance.

**Register layout.** Phase register = qubits `[0, m)`. The arithmetic workspace starts
at `m`: within a multiplier at offset `off`, `off+1` is the flag, `off+2` starts the
Cuccaro block (read/target interleaved: target bit `i` at `off+2+2i+1`), and the
multiplier register begins at `off+2+2·bits+1`.

**Primitives** (`npar_H`, `QFTinv`, `measure_phase`) are *named* unitaries, not opaque
escape hatches: the repo does not gate-decompose the inverse QFT for vanilla Shor, and
the phase measurement is the Born-rule step. All ARITHMETIC is fully expanded below.

## 1. The top-level program

```
npar_H(m)
for j in 0 ..< m do
  controlled by qubit j:
    modMulMCP(off=m, bits=bits, N=N, a=a^(2^(m-1-j)) mod N, ainv=ainv^(2^(m-1-j)) mod N)
QFTinv(m)
measure_phase(m)
```

Matching the repo's definition (`QuantumPrimitives.lean:157`):
`QPE_var = npar_H m ; controlled_powers (map_qubits (·+m) ∘ f) m ; QFTinv m`, with
`QPE_var_lsb m anc f = QPE_var m anc (fun j => f (revIndex m j))`, `revIndex m j = m-1-j`
— which is why the exponent at phase qubit `j` is `2^(m-1-j)`.

## 2. The gadget library (each gadget defined exactly once)

Gadgets are listed bottom-up: each is defined only in terms of the ones above it,
bottoming out in the elementary gates `X`, `CX` (CNOT), `CCX` (Toffoli).

```
gadget MAJ(a, b, c)   -- majority: CX c b ; CX c a ; CCX a b c
  CX(c, b)
  CX(c, a)
  CCX(a, b, c)

gadget UMA(a, b, c)   -- unmajority-and-add: CCX a b c ; CX c a ; CX a b
  CCX(a, b, c)
  CX(c, a)
  CX(a, b)

gadget MAJinv(a, b, c)   -- inverse majority: CCX a b c ; CX c a ; CX c b
  CCX(a, b, c)
  CX(c, a)
  CX(c, b)

gadget majChain(n, q)   -- MAJ on the triple at q+2k, ascending
  for k in 0 ..< n do
    MAJ(a=q+2·k, b=q+2·k+1, c=q+2·k+2)

gadget majChainInv(n, q)   -- MAJinv on the triple at q+2(n-1-k), descending
  for k in 0 ..< n do
    MAJinv(a=q+2·(n-1-k), b=q+2·(n-1-k)+1, c=q+2·(n-1-k)+2)

gadget umaChainRev(n, q)   -- UMA on the triple at q+2(n-1-k), descending
  for k in 0 ..< n do
    UMA(a=q+2·(n-1-k), b=q+2·(n-1-k)+1, c=q+2·(n-1-k)+2)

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

gadget cAddModN(bits, q, N, c, ctrl, flag)   -- controlled modular add-constant: target += c mod N iff ctrl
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

gadget swapAccMult(off, bits)   -- swap accumulator ↔ multiplier register
  for s in 0 ..< bits do
    qubitSwap(a=off+2+2·s+1, b=off+2+2·bits+1+s)

gadget revRegSwap(n, oA, oB)   -- reverse-pairing register swap
  for r in 0 ..< n do
    qubitSwap(a=oA+r, b=oB+n-1-r)

gadget encodeAdapter(off, bits)   -- data register ↔ multiplier register layout
  revRegSwap(n=bits, oA=off, oB=off+bits+2+2·bits+1)

gadget modMulConst(off, bits, N, a)   -- accumulator += a·x mod N  (shift-and-add over the multiplier bits)
  for w in 0 ..< bits do
    cAddModN(bits=bits, q=off+2, N=N, c=(a·2^(w)) mod N, ctrl=off+2+2·bits+1+w, flag=off+1)

gadget modMulInPlace(off, bits, N, a, ainv)   -- x ↦ a·x mod N in place: compute ; swap ; uncompute
  modMulConst(off=off, bits=bits, N=N, a=a)
  swapAccMult(off=off, bits=bits)
  modMulConst(off=off, bits=bits, N=N, a=(N-ainv) mod N)

gadget modMulMCP(off, bits, N, a, ainv)   -- THE modular multiplier at the MCP layout: encode ; in-place ; encode
  encodeAdapter(off=off, bits=bits)
  modMulInPlace(off=off+bits, bits=bits, N=N, a=a, ainv=ainv)
  encodeAdapter(off=off, bits=bits)
```

## 3. Fully expanded to elementary gates

`Circ.expand shorGadgets 16 shorProgram` inlines every gadget call. The readable
program above and this elementary circuit are the SAME object.

```
npar_H(m)
for j in 0 ..< m do
  controlled by qubit j:
    for r in 0 ..< bits do
      CX(m+r, m+bits+2+2·bits+1+bits-1-r)
      CX(m+bits+2+2·bits+1+bits-1-r, m+r)
      CX(m+r, m+bits+2+2·bits+1+bits-1-r)
    for w in 0 ..< bits do
      unless ((a^(2^(m-1-j)) mod N)·2^(w)) mod N = 0:
        for b in 0 ..< bits do
          if bit b of ((a^(2^(m-1-j)) mod N)·2^(w)) mod N:
            CX(m+bits+2+2·bits+1+w, m+bits+2+2·b+2)
        for k in 0 ..< bits do
          CX(m+bits+2+2·k+2, m+bits+2+2·k+1)
          CX(m+bits+2+2·k+2, m+bits+2+2·k)
          CCX(m+bits+2+2·k, m+bits+2+2·k+1, m+bits+2+2·k+2)
        for k in 0 ..< bits do
          CCX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1, m+bits+2+2·(bits-1-k)+2)
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k))
          CX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1)
        for b in 0 ..< bits do
          if bit b of ((a^(2^(m-1-j)) mod N)·2^(w)) mod N:
            CX(m+bits+2+2·bits+1+w, m+bits+2+2·b+2)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-N:
            X(m+bits+2+2·b+2)
        for k in 0 ..< bits do
          CX(m+bits+2+2·k+2, m+bits+2+2·k+1)
          CX(m+bits+2+2·k+2, m+bits+2+2·k)
          CCX(m+bits+2+2·k, m+bits+2+2·k+1, m+bits+2+2·k+2)
        CX(m+bits+2+2·bits, m+bits+1)
        for k in 0 ..< bits do
          CCX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1, m+bits+2+2·(bits-1-k)+2)
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k))
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k)+1)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-N:
            X(m+bits+2+2·b+2)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-N:
            CX(m+bits+1, m+bits+2+2·b+2)
        for k in 0 ..< bits do
          CX(m+bits+2+2·k+2, m+bits+2+2·k+1)
          CX(m+bits+2+2·k+2, m+bits+2+2·k)
          CCX(m+bits+2+2·k, m+bits+2+2·k+1, m+bits+2+2·k+2)
        for k in 0 ..< bits do
          CCX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1, m+bits+2+2·(bits-1-k)+2)
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k))
          CX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-N:
            CX(m+bits+1, m+bits+2+2·b+2)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-((a^(2^(m-1-j)) mod N)·2^(w)) mod N:
            CX(m+bits+2+2·bits+1+w, m+bits+2+2·b+2)
        for k in 0 ..< bits do
          CX(m+bits+2+2·k+2, m+bits+2+2·k+1)
          CX(m+bits+2+2·k+2, m+bits+2+2·k)
          CCX(m+bits+2+2·k, m+bits+2+2·k+1, m+bits+2+2·k+2)
        CX(m+bits+2+2·bits, m+bits+1)
        for k in 0 ..< bits do
          CCX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1, m+bits+2+2·(bits-1-k)+2)
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k))
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k)+1)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-((a^(2^(m-1-j)) mod N)·2^(w)) mod N:
            CX(m+bits+2+2·bits+1+w, m+bits+2+2·b+2)
        CX(m+bits+2+2·bits+1+w, m+bits+1)
    for s in 0 ..< bits do
      CX(m+bits+2+2·s+1, m+bits+2+2·bits+1+s)
      CX(m+bits+2+2·bits+1+s, m+bits+2+2·s+1)
      CX(m+bits+2+2·s+1, m+bits+2+2·bits+1+s)
    for w in 0 ..< bits do
      unless (((N-ainv^(2^(m-1-j)) mod N) mod N)·2^(w)) mod N = 0:
        for b in 0 ..< bits do
          if bit b of (((N-ainv^(2^(m-1-j)) mod N) mod N)·2^(w)) mod N:
            CX(m+bits+2+2·bits+1+w, m+bits+2+2·b+2)
        for k in 0 ..< bits do
          CX(m+bits+2+2·k+2, m+bits+2+2·k+1)
          CX(m+bits+2+2·k+2, m+bits+2+2·k)
          CCX(m+bits+2+2·k, m+bits+2+2·k+1, m+bits+2+2·k+2)
        for k in 0 ..< bits do
          CCX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1, m+bits+2+2·(bits-1-k)+2)
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k))
          CX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1)
        for b in 0 ..< bits do
          if bit b of (((N-ainv^(2^(m-1-j)) mod N) mod N)·2^(w)) mod N:
            CX(m+bits+2+2·bits+1+w, m+bits+2+2·b+2)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-N:
            X(m+bits+2+2·b+2)
        for k in 0 ..< bits do
          CX(m+bits+2+2·k+2, m+bits+2+2·k+1)
          CX(m+bits+2+2·k+2, m+bits+2+2·k)
          CCX(m+bits+2+2·k, m+bits+2+2·k+1, m+bits+2+2·k+2)
        CX(m+bits+2+2·bits, m+bits+1)
        for k in 0 ..< bits do
          CCX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1, m+bits+2+2·(bits-1-k)+2)
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k))
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k)+1)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-N:
            X(m+bits+2+2·b+2)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-N:
            CX(m+bits+1, m+bits+2+2·b+2)
        for k in 0 ..< bits do
          CX(m+bits+2+2·k+2, m+bits+2+2·k+1)
          CX(m+bits+2+2·k+2, m+bits+2+2·k)
          CCX(m+bits+2+2·k, m+bits+2+2·k+1, m+bits+2+2·k+2)
        for k in 0 ..< bits do
          CCX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1, m+bits+2+2·(bits-1-k)+2)
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k))
          CX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-N:
            CX(m+bits+1, m+bits+2+2·b+2)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-(((N-ainv^(2^(m-1-j)) mod N) mod N)·2^(w)) mod N:
            CX(m+bits+2+2·bits+1+w, m+bits+2+2·b+2)
        for k in 0 ..< bits do
          CX(m+bits+2+2·k+2, m+bits+2+2·k+1)
          CX(m+bits+2+2·k+2, m+bits+2+2·k)
          CCX(m+bits+2+2·k, m+bits+2+2·k+1, m+bits+2+2·k+2)
        CX(m+bits+2+2·bits, m+bits+1)
        for k in 0 ..< bits do
          CCX(m+bits+2+2·(bits-1-k), m+bits+2+2·(bits-1-k)+1, m+bits+2+2·(bits-1-k)+2)
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k))
          CX(m+bits+2+2·(bits-1-k)+2, m+bits+2+2·(bits-1-k)+1)
        for b in 0 ..< bits do
          if bit b of 2^(bits)-(((N-ainv^(2^(m-1-j)) mod N) mod N)·2^(w)) mod N:
            CX(m+bits+2+2·bits+1+w, m+bits+2+2·b+2)
        CX(m+bits+2+2·bits+1+w, m+bits+1)
    for r in 0 ..< bits do
      CX(m+r, m+bits+2+2·bits+1+bits-1-r)
      CX(m+bits+2+2·bits+1+bits-1-r, m+r)
      CX(m+r, m+bits+2+2·bits+1+bits-1-r)
QFTinv(m)
measure_phase(m)
```
