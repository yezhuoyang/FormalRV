> **STATUS 2026-07-25 — SUPERSEDED IN PART BY THE LANGUAGE MERGE.**
> There is now exactly ONE circuit language, `FormalRV/Shor/Program/GateLang.lean`
> (18 `Circ` constructors). The fork `GateLangX.lean` has been deleted and its whole
> function surface folded into `GateLang`. Where this document describes the fork's
> *deletions* — `prim`, `GPred`, `forRangeH`, `forRangeDown` — those were REVERSED by the
> merge: all four are back, because the vanilla-Shor `Circ.toGate` ≡ repo-`Gate` capstone
> (`Equiv.modMulMCP_toGate`) is a TERM equality that rests on them. What the merge kept from
> the fork: `H`/`Rz`/`measure`/`cif`/`inv`, `GExpr.idx`, `instantiate`, `reverse`, `toGate?`,
> `Cost`, the executable `run*` semantics and all the decidable guards. `prim` is no longer an
> escape hatch either way: `basisDefined`, `reverseOk`, `cost?`, `toGate?` and `comReady` all
> REFUSE it. See `MERGE_PLAN.md`.

# The two Gidney programs in `Circ` — a language stress-test

*Hand-written design study (NOT generated — unlike [SHOR_PROGRAM.md](SHOR_PROGRAM.md)). Nothing here
is implemented; no Lean file was changed.*

**Purpose.** `GateLang.lean`'s docstring claims the language is *"general / reusable by design — it must
express not only vanilla Shor but the (more complex, but clearly defined) gadgets of Gidney–Ekerå 2021
and Gidney 2025."* This document tests that claim by writing both programs out against the repo's
**actual** circuit objects, and reports where the claim holds and where it breaks.

Every gadget below is transcribed from a real definition; the source is cited at each one. Constructs
that **do not exist in `Circ`/`GExpr` today** are marked ⚠ and collected in Part C.

**Verdict up front.** GE2021 is ~90% expressible today and the missing 10% is mechanical. Gidney 2025 is
**not** expressible — it needs uninterpreted table symbols. Separately, I found one **real semantic bug**
in the existing language (`toGate` silently discards `ctrl`, Part C0) that matters before anything is
proven through `toGate`.

---

## Part A — Gidney–Ekerå 2021 (20M noisy qubits, 8 hours)

Papers/objects: `ehTwoBaseWindowedInPlaceReducedFoldAtMul`
([EHMulFoldTwoBase.lean:212](../../Audit/GidneyEkera2021/Modexp/MulFold/EHMulFoldTwoBase.lean#L212)),
`windowedExpInPlaceQ` ([WindowedExpInPlaceQ.lean:1153](../../Arithmetic/Windowed/WindowedExpInPlaceQ.lean#L1153)),
`gidneyAdder` ([Adder/Gidney.lean:574](../../Arithmetic/Adder/Gidney.lean#L574)),
`scIQFTAt` ([SemiClassicalTwoRegIQFT.lean:119](../../QFT/SemiClassical/SemiClassicalTwoRegIQFT.lean#L119)).

### A.0 Parameters and layout

```
bits      data width (RSA modulus N)          cm        oblivious-carry-runway pad width
wEmax     max exponent-window width           wMmax     max multiplier-window width
nX, nY    number of g- / y_inv- windows       wX[·],wY[·]  per-window widths  ⚠ table-valued
g,ginv    base and its inverse mod N          y_inv, y_inv_inv   the EH second base
Le      = prefixW(wY,nY) + prefixW(wX,nX)     ⚠ prefixW is a SUM over a table

ctrlIdx  = 0                                  lookup ctrl wire
addrBase = 1                                  address/AND block, 2·(wEmax+wMmax) wires
accBase  = 1 + 2·(wEmax+wMmax)                Gidney adder block, span = 3·bits+2
yBase    = accBase + 3·bits + 2               the y (accumulator-partner) register
eBase    = yBase + bits                       exponent register, width Le
```

Gidney-adder wire convention ([RippleCarryAdderDef.lean:40-49](../../Arithmetic/RippleCarryAdder/RippleCarryAdderDef.lean#L40-L49)),
shifted to base `q`: read `q+3i`, target `q+3i+1`, carry `q+3i+2`, span `3n+2`.

### A.1 Top-level program

```
# Ekerå–Håstad: TWO exponent registers, superposed, then ONE fold of in-place
# windowed multiplications, then a two-register semi-classical inverse QFT.

npar_H(Le)                                          on [eBase, eBase+Le)
cosetPrep(bits, cm, N)                              # coset representation (runway band)
for s in 0 ..< nY+nX do
  ehWindowInPlaceAtMul(s = s, ...)                  # one in-place windowed mul round
scTwoRegIQFT(eBase, prefixW(wY,nY), prefixW(wX,nX)) # ⚠ semi-classical, see C4/C5
measure_exponents(eBase, Le)
```

Matching `ehWindowInPlaceReducedFoldAtMul … (concatWidths wY wX nY) (mixedScheduleV g y_inv …)`: the
fold is over `nY+nX` passes, window `s` using base `y_inv` when `s < nY` and `g` otherwise — that
`if s < nY` is ⚠ (no comparison predicate, Part C3).

### A.2 Gadget library

Bottom-up; each defined once. **All of these expand to X/CX/CCX/mz with today's `Circ`.**

```
gadget cxCascade(n, srcBase, dstBase)      -- CX src_i → dst_i,  i < n
  for i in 0 ..< n do
    CX(srcBase+i, dstBase+i)

gadget regSwap(n, aBase, bBase)            -- SWAP via three cascades
  cxCascade(n=n, srcBase=aBase, dstBase=bBase)
  cxCascade(n=n, srcBase=bBase, dstBase=aBase)
  cxCascade(n=n, srcBase=aBase, dstBase=bBase)

-- Gidney logical-AND ripple adder  (RippleCarryAdderDef.lean:67-113)
gadget gidneyFirst(q)                      -- bit 0: CCX + 2 propagation CXs
  CCX(q+0, q+1, q+2)
  CX(q+2, q+3)
  CX(q+2, q+4)

gadget gidneyInterior(q, i)                -- bit i: CCX + chain CX + 2 propagation CXs
  CCX(q+3·i, q+3·i+1, q+3·i+2)
  CX(q+3·(i-1)+2, q+3·i+2)
  CX(q+3·i+2, q+3·(i+1))
  CX(q+3·i+2, q+3·(i+1)+1)

gadget gidneyLast(q, i)                    -- last bit: CCX + chain CX, no propagation
  CCX(q+3·i, q+3·i+1, q+3·i+2)
  CX(q+3·(i-1)+2, q+3·i+2)

gadget gidneyForward(n, q)                 -- bits 0 .. n-2 with propagation, then last
  gidneyFirst(q=q)
  for i in 1 ..< n-1 do
    gidneyInterior(q=q, i=i)
  gidneyLast(q=q, i=n-1)

gadget finalCxCascade(n, q)                -- stamp the sum onto the target
  for i in 0 ..< n do
    CX(q+3·i, q+3·i+1)

gadget gidneyMeasReverse(n, q)             -- MEASURED carry release (Toffoli-free)
  CX(q+3·(n-2)+2, q+3·(n-1)+2)             -- MeasuredAdderDef.lean:97
  measure→reset(q+3·(n-1)+2)
  for k in 0 ..< n-1 do                    -- descending propagation reverse
    CX(q+3·(n-3-k)+2, q+3·(n-2-k)+2)
    measure→reset(q+3·(n-2-k)+2)

gadget gidneyAddMeasured(n, q)             -- THE measured adder (n Toffoli, half the reversible)
  gidneyForward(n=n, q=q)                  -- MeasuredAdderDef.lean:368
  finalCxCascade(n=n, q=q)
  gidneyMeasReverse(n=n, q=q)

-- Babbush unary-iteration QROM read   (MeasUncomputeAt.lean:71)
gadget unaryQROM(d, W, T, addrBase, ancBase, ctrl, base, posBase)
  if d = 0:                                -- ⚠ needs `isZero d`; d is a LOOP depth, see C3
    for j in 0 ..< W do
      if bit j of T(base):                 -- ⚠ T is a table symbol, see C1
        CX(ctrl, posBase+j)
  else:
    CCX(ctrl, addrBase+d-1, ancBase+d-1)                       -- anc ← ctrl ∧ bit_{d-1}
    unaryQROM(d=d-1, ctrl=ancBase+d-1, base=base+2^(d-1), ...) -- bit = 1 half
    CX(ctrl, ancBase+d-1)                                      -- anc ← ctrl ∧ ¬bit
    unaryQROM(d=d-1, ctrl=ancBase+d-1, base=base, ...)         -- bit = 0 half
    CX(ctrl, ancBase+d-1)                                      -- restore
    measure→reset(ancBase+d-1)                                 -- measured uncompute

gadget copyWindowTo(w, srcBase, j, dstBase)     -- copy exponent window j into the address
  for i in 0 ..< w do
    CX(srcBase+j·w+i, dstBase+i)

gadget lookupAdd(w, W, T, bits, addrBase, ancBase, q)   -- read · add · unread (Bennett)
  unaryQROM(d=w, W=W, T=T, addrBase=addrBase, ancBase=ancBase, posBase=q, ctrl=0, base=0)
  gidneyAddMeasured(n=bits, q=q)
  unaryQROM(d=w, W=W, T=T, addrBase=addrBase, ancBase=ancBase, posBase=q, ctrl=0, base=0)

gadget accYSwap(w, bits)                   -- swap accumulator ↔ y register (WindowedInPlace:333)
  regSwap(n=bits, aBase=1+2·w+1, bBase=1+2·w+3·bits+2)

gadget expWindowStep(w, wM, T, bits, q, yBase, eBase, k, j)
  copyWindowTo(w=wM, srcBase=yBase, j=j, dstBase=1)
  lookupAdd(w=w, W=bits, T=T, bits=bits, addrBase=1, ancBase=1+wM, q=q)
  copyWindowTo(w=wM, srcBase=yBase, j=j, dstBase=1)

gadget expWindowPass(w, wM, T, bits, q, yBase, eBase, k, numWin)
  for j in 0 ..< numWin do
    expWindowStep(w=w, wM=wM, T=T, bits=bits, q=q, yBase=yBase, eBase=eBase, k=k, j=j)

gadget ehWindowInPlaceAtMul(s, ...)        -- compute ; swap ; uncompute  (WindowedExpInPlaceQ:959)
  expWindowPass(T = expTableModNV,    ...)
  accYSwap(w=wEmax+wMmax, bits=bits)
  expWindowPass(T = expTableInvModNV, ...)
```

### A.3 The lookup tables ARE closed `GExpr` — the pleasant surprise

This is the single most important positive finding. GE2021's per-window tables are **pure arithmetic**,
so they need no new language feature:

```
expTable        g_k    wM j addr  =  g_k^(addr / 2^wM) · (2^wM)^j · (addr mod 2^wM)
expTableInvModNV g_kinv N wM wk j addr
                = ((N - g_kinv^((addr / 2^wM) mod 2^wk) mod N) · (2^wM)^j · (addr mod 2^wM)) mod N
```

([WindowedExpStep.lean:148](../../Arithmetic/Windowed/WindowedExpStep.lean#L148),
[EHWindowInPlaceReducedAt.lean:237](../../Audit/GidneyEkera2021/Modexp/WindowInPlace/EHWindowInPlaceReducedAt.lean#L237)).
Every operator here — `^ · / mod -` — already exists in `GExpr`. So `if bit j of T(v)` inside the QROM
leaf expands with **today's** `GPred.testBit`, exactly as vanilla Shor's `prepConst` does. **GE2021's
arithmetic core needs no table extension.**

### A.4 What GE2021 still cannot say

| Missing | Where it bites | Part |
|---|---|---|
| `wX[·]`, `wY[·]` per-window widths as table symbols | `concatWidths`, every window's address width | C1 |
| `prefixW w j = ∑_{k<j} w k` | **every EH qubit index** is stated relative to it | C2 |
| `if s < nY` (comparison predicate) | `concatWidths`, `mixedScheduleV` base selection | C3 |
| `H`, `Rz`, `CZ` | `scIQFTAt` — the resource-realistic QFT | C4 |
| measure-and-**keep** + classical feedforward | semi-classical QFT's whole point | C5 |
| structural `inverse(·)` | the uncompute pass is the literal reverse of the compute pass | C6 |

---

## Part B — Gidney 2025 (< 1M noisy qubits)

Objects: `perPrimeBodyFullRev`
([PerPrimeBodyFullRev.lean:170](../../Audit/Gidney2025/Modexp/PerPrimeRev/PerPrimeBodyFullRev.lean#L170)),
`gidney2025RealModexp` / the eight rows
([RealModexpCircuit.lean](../../Audit/Gidney2025/Modexp/Assembly/RealModexpCircuit.lean)),
`gidneyModAddFixup` ([Def.lean:135](../../Arithmetic/ModularAdder/GidneySubtractFixup/Def.lean#L135)),
`phaseupSkeleton` ([PhaseupDef.lean:66](../../Arithmetic/Phaseup/PhaseupDef.lean#L66)).

Gidney 2025 runs Chevignard–Fouque–Schrottenloher: instead of a modexp mod `N`, it accumulates a
**discrete log** `D`, reduces it modulo `p−1` for each prime `p` of an RNS basis `P`, and folds the
per-prime residues with a Berry phaseup. The shape is an **eight-row loop schedule**, not a QPE ladder.

### B.0 Parameters

```
P[·]      the RNS prime basis          ⚠ table symbol, NO closed form  (this is the blocker)
|P|       basis size (21640 actual)    C[·]  the per-window add constants  ⚠ table symbol
w1,w3,w4  window widths per loop       W1,W3,W4  windows per loop
ell       residue register width       lenm  modulus-register width
Tfam[k][·]  per-window lookup table    ⚠ two-index table symbol
```

### B.1 Top-level program

```
# One shot of the Gidney-2025 modexp. E(shots) = 9.2 multiplies the FACTORING cost,
# it is NOT part of one circuit  (RealModexpCircuit.lean:22-33).

for k in 0 ..< (|P|+1)·W1 do  loop1Body(k)        # windowed accumulate of D into Q_dlog
for k in 0 ..< |P|·lenm  do   loop2Body(k)        # compress D mod (p-1)
loop3Startup                                       # one width-2·w3 QROM read
for k in 0 ..< |P|·W3   do    loop3Body(k)        # per-prime windowed modexp
for i in 0 ..< |P|·W4/2 do    loop4PairBody(i)    # residue fold + phaseup (window PAIRS)
for i in 0 ..< |P|·W3/2 do    unloop3PairBody(i)  # uncompute loop3 (window PAIRS)
unloop3Cleanup                                     # one width-2·w3 phaseup
for k in 0 ..< |P|·lenm do    unloop2Body(k)      # uncompute loop2
```

Note the honest modelling already in the repo: loop4/unloop3 have **fractional** per-window averages
(1.5 adds / 2.5 lookups), realized as **2-window pair bodies** iterated half as many times
([RealModexpCircuit.lean:42-48](../../Audit/Gidney2025/Modexp/Assembly/RealModexpCircuit.lean#L42-L48)).
A `Circ` `forRange` reproduces this exactly.

### B.2 Gadget library

```
gadget copyWindowTo(w, srcBase, j, dstBase)        -- as in Part A
gadget unaryQROM(...)                              -- as in Part A (Babbush tree)
gadget gidneyAddMeasured(n, q)                     -- as in Part A

-- loop1 window step  (RealModexpLoop1Contig.lean:81)
gadget contigWindowAddStep(w, bits, dlogBase, addBase, ancBase, addrBase, yBase, T, j)
  copyWindowTo(w=w, srcBase=yBase, j=j, dstBase=addrBase)
  unaryQROM(d=w, W=bits, T=T, addrBase=addrBase, ancBase=ancBase, posBase=addBase, ctrl=0, base=0)
  gidneyAddMeasured(n=bits, q=dlogBase)            -- relocated adder: addend at addBase
  for k in 0 ..< bits do
    measure→reset(addBase+k)                       -- mzList: release the addend
  copyWindowTo(w=w, srcBase=yBase, j=j, dstBase=addrBase)

-- loop2 compress step: V ← (V−c mod 2^(n+1)); if bit n then V += c   (RealModexpLoop2Contig:607)
gadget contigCompressStep(dlogBase, addBase, nlow, p, n)
  addConst(bits=n+1, q=dlogBase, c=2^(n+1)-p)      -- two's-complement subtract
  CX(dlogBase+n, addBase)                          -- copy the underflow bit to the flag
  condAdd(bits=n, q=dlogBase, c=p, flag=addBase)   -- conditional add-back
  measure→reset(addBase)                           -- release the flag

gadget rowLoop2(dlogBase, addBase, bits, nlow, p)
  for t in 0 ..< bits-nlow do                      -- DESCENDING in the repo (.reverse)
    contigCompressStep(dlogBase=dlogBase, addBase=addBase, nlow=nlow, p=p,
                       n=bits-1-t)

-- Gidney modular add with subtract-fixup  (GidneySubtractFixup/Def.lean:135)
gadget gidneyModAddFixup(bits, p, c)
  addConstMeasured(bits=bits+1, c=2^(bits+1)-(p-c))   -- subtract  T2 = p−c
  CX(3·bits+1, 3·(bits+1)+2)                          -- copy underflow Q → flag
  condAddP(bits=bits+1, flag=3·(bits+1)+2, p=p)       -- conditional +p
  measure→reset(3·(bits+1)+2)                         -- release the flag

-- Berry split phaseup: one-hot the hi half, CZ-walk the lo half, un-one-hot  (PhaseupDef.lean:66)
gadget phaseupSkeleton(w1, w2, base)
  ...                                              -- ⚠ CZ leaves: no CZ in Circ, see C4

-- loop4 window-PAIR body  (RealModexpCircuit.lean:146)
gadget loop4PairBody(f, w4, i, base)
  gidneyModAddFixup(bits=f, p=P[2·i],   c=C[2·i])        -- ⚠ P[·], C[·] table symbols
  gidneyModAddFixup(bits=f, p=P[2·i],   c=C[2·i])
  gidneyModAddFixup(bits=f, p=P[2·i+1], c=C[2·i+1])
  unaryQROM(d=w4, W=f, T=Tfam[2·i],   addrBase=base, ancBase=base+w4, ...)   -- ×3
  unaryQROM(d=w4, W=f, T=Tfam[2·i+1], addrBase=base, ancBase=base+w4, ...)   -- ×2
  phaseupSkeleton(w1=(w4+1)/2, w2=w4/2, base=base)
  phaseupSkeleton(w1=(w4+1)/2, w2=w4/2, base=base+1)
```

### B.3 Why Gidney 2025 is BLOCKED today

Unlike GE2021, **the tables have no closed form.** `Pf k` is *"the k-th prime of the RNS basis"* and
`Tfam k` is *"the lookup table for window k"* — both are `Nat → Nat` parameters supplied at the call
site, with `|P| = 21640` entries. There is no `GExpr` that denotes them: `GExpr` is
`var | lit | add | sub | mul | div | pow | mod`, a closed arithmetic grammar. You cannot write `P[2·i]`.

Three honest options, in preference order:

1. **Add uninterpreted function symbols to `GExpr`** (C1). `P`, `C`, `Tfam` become declared symbols;
   the manifest carries their defining data (or their characteristic property). This is the right fix
   and it is small.
2. Keep them as `Circ.prim` arguments — but then the QROM leaf `if bit j of T(v)` cannot be expanded,
   so the program never reaches elementary gates and the whole "readable program = elementary circuit"
   guarantee is lost for this paper.
3. Instantiate at a concrete `P` — freezes 21640 primes into the AST. Defeats "parametric" and would
   make the digest enormous.

---

## Part C — Language verdict and proposed design changes

### C0. ⚠ **`toGate` is total on `ctrl` but erases it — add the guard before Phase 1A**

*(Read against `GateLang.lean` as of this writing; the file is actively being edited — the `.embed`
constructor landed mid-review — so re-check line numbers.)*

`Circ.toGate` erases the control:

```lean
| .ctrl _ b    => b.toGate env          -- control qubit DROPPED
```

while `applyNat` honours it:

```lean
| .ctrl c b,   f => if f (c.eval env) then b.applyNat env f else f
```

so the two denotations of the same syntax **disagree on `ctrl`**.

**In fairness, this is already understood**, and I want to state it accurately rather than as a
discovered bug. `Equiv.lean:142-143` says explicitly: *"the `ctrl` constructor never appears inside the
arithmetic gadgets (the repo's `controlled_powers` applies control at the `BaseUCom` level, above
`Gate`), so no `ctrl` rule is needed for this transfer."* That reasoning is correct, and for the vanilla
arithmetic transfer the erasure is never exercised.

**The residual risk is that the guard is a comment, not a side-condition.** `toGate` is a *total*
function that silently accepts `ctrl`, and the frozen top-level `shorProgram` **does** contain
`ctrl (var "j")` — so `Circ.toGate [] shorProgram` denotes an *uncontrolled* modmult, and nothing in the
type system says so. Vanilla never calls it there; Gidney 2025's controlled rows would be silently
mis-valued and under-counted if anyone did.

**Fix (cheap):** add `Circ.ctrlFree : Circ → Bool` and carry it as a hypothesis on the `toGate`
theorems — exactly mirroring the existing `Circ.noCall` discipline, which is already the right precedent
in this file. Alternatively return `Option Gate`. Either way the invariant becomes checkable rather than
remembered. **Cheapest item in this document; do it before `toGate` carries any proof weight.**

### C1. Uninterpreted table symbols — **BLOCKING for Gidney 2025**

```lean
inductive GExpr where
  | ...
  | app (name : String) (args : List GExpr)     -- NEW: P[i], C[i], Tfam[k][v], wX[j]
```
`GExpr.eval` takes an extra table environment `List (String × (List Nat → Nat))`. Substitution and
pretty-printing are one line each. This single addition unblocks Gidney 2025's RNS basis **and**
GE2021's per-window width schedules `wX[·]`/`wY[·]`.

### C2. Bounded sums — **BLOCKING for GE2021's EH layout**

```lean
  | sumRange (v : String) (lo hi : GExpr) (body : GExpr)   -- ∑_{v ∈ [lo,hi)} body
```
`prefixW w j = ∑_{k<j} w k` ([EHPartialWindow.lean:40](../../Audit/GidneyEkera2021/Modexp/WindowPass/EHPartialWindow.lean#L40))
is the base offset of **every** EH register. Without it, no EH qubit index can be written. With C1 + C2,
`prefixW wY nY` is literally `sumRange "k" 0 nY (app "wY" [var "k"])`.

### C3. Comparison predicates

```lean
inductive GPred where
  | testBit (c n : GExpr) | isZero (e : GExpr)
  | lt (a b : GExpr)                                        -- NEW
```
`concatWidths wY wX nY = fun k => if k < nY then wY k else wX (k-nY)` needs it, as does
`mixedScheduleV`'s base selection and Gidney 2025's `trunc`. Note `isZero` is already a special case
(`lt e 1`), so this generalizes rather than accretes.

### C4. Phase gates — **or resource counts silently read zero**

`Circ` has X/CX/CCX/mz/prim only. Both papers need `H`, `Rz(θ)`, `CZ`, `S`, `T`:

- `phaseupSkeleton`'s CZ leaves (Gidney 2025 counts phaseups in its headline);
- `scIQFTAt`'s ladder is `controlled_Rz` at angle `−π/2^(j−k)` then `H`.

Today these must be `prim`, and **`prim` maps to `Gate.I` in `toGate` and to identity in `applyNat`** —
so a `prim` contributes **exactly zero** to any count derived from the AST. That is fine for vanilla
(`QFTinv` is genuinely outside the `Gate` IR and vanilla never costs it) but it is a **soundness hazard
for a resource manifest**: an auditor reading the AST sees a phaseup and gets a zero.

**Recommendation:** whether or not you add real phase constructors, give `prim` a *declared* entry in the
environment — a `PrimDef` carrying `tcount`/`toffoli` and a pointer to its `BaseCom` denotation — so
`prim` is an *audited abstraction*, not a silent zero. This is the same discipline `GadgetDef` already
applies to `call`.

### C5. Measurement outcomes and feedforward

`mz` measures-and-**resets**, discarding the outcome (`setBit f q false`) — matching `EGate.mz` exactly,
which is why every *measured-uncompute* use in both papers (loop1's `mzList`, `gidneyModAddFixup`'s flag
release, the QROM ancilla clear, `gidneyMeasReverse`) transcribes verbatim. **That is a genuine win: the
language already covers measured uncompute.**

What it cannot express is the semi-classical QFT, where the rotation on wire `k` is *classically
controlled by the measured outcomes of wires > k*. Two routes:

- **(a) Keep it out of the language.** Declare `scTwoRegIQFT` a `prim` and lean on the existing proof
  that the semi-classical marginal equals the coherent object
  (`SemiClassicalTwoRegIQFT.lean`, already closed). **Recommended** — it is done, and it keeps the
  language reversible-plus-reset.
- **(b) Add classical variables** (`measure q into "c"` + `cif "c" body`). Much larger change: `applyNat`'s
  state type must become `(Nat → Bool) × Store`, and every existing gadget proof re-types.

Do **not** do (b) for the program layer's first version.

### C6. Structural inverse

```lean
  | inv (body : Circ)        -- NEW: applyNat = inverse action; toGate = structural reverse
```
Both papers build uncompute passes as the literal reverse of a compute pass (`unloop2`/`unloop3`,
`unmulConcrete := reverse radd` in
[ModExpAtUnmul.lean](../../Audit/GidneyEkera2021/Modexp/AtMul/ModExpAtUnmul.lean)). Without `inv`, each
reverse is transcribed by hand — doubling the audited surface and re-opening "is this really the
inverse?" as a proof obligation every time. With `inv`, it is `rfl`. **Highest value-per-line of any
item here**, and it costs one constructor plus an involution lemma.

### C7–C9. Three further defects, found only by BUILDING it

The items above came from reading. These three came from actually implementing both programs in
[GateLang.lean](GateLang.lean) and running them — they were invisible on paper.

**C7. Recursive gadgets need `ite`-pruning during expansion.** The Babbush QROM is recursive
(its body calls itself twice, guarded by `ite (isZero d)`). `expand` inlines *both* branches at
every step, so the term doubles per level and never bottoms out: fuel `k` gives `2^k` nodes.
Fixed with `expandE`, which evaluates a guard whose predicate is closed and keeps only the live
branch. Without this, neither paper's lookup is expressible at all.

**C8. A recursive gadget with a SYMBOLIC depth cannot be expanded — only instantiated.** In
GE2021 the QROM depth is `wY[s]`: a table symbol applied to a *loop variable*, so the guard is
never closed and even `expandE` cannot prune it. This is the real boundary between the
*parametric* program (what gets frozen and hashed) and a *concrete* circuit (what can be run or
counted). `instantiate` crosses it: inline calls, evaluate `ite` in the current environment,
unroll loops at concrete bounds. **The manifest should hash the parametric term; every
numerical check runs on `instantiate` of it.**

**C9. `applyNat` is exponential when evaluated — the language needs an executable twin.** The
state is a closure `Nat → Bool` and `seq` is `b.applyNat (a.applyNat f)`, so the inner call is
an unshared thunk that is re-evaluated on every wire read: building an `n`-gate chain costs
`2^n`. Measured on this language: 10 gates instant, **100 gates does not terminate**. This
defect is present *verbatim* in the existing [GateLang.lean](GateLang.lean) `applyNat`; it has
simply never been evaluated on a circuit long enough to expose it, because vanilla Shor's
`#eval`s stop at ~20 gates. The fix is not to change the proof semantics (the function form is
the right shape for proofs) but to add `run`/`runAt` over `Array Bool` — O(gates) — and use it
for all testing. The two agree on small circuits (checked).

**C10. Silent defaults — the same defect class as C0/C4, which I had reproduced.** Asking "is
the primitive layer *well defined* now?" turned up three more total-but-lying functions, each
demonstrated before being fixed:

| Silent default | Symptom (measured) | Fix |
|---|---|---|
| `H`/`CZ`/`cphase`/`prim`/`call` = identity in the basis semantics | `H;CZ;cphase` on `0b101` returned **exactly the same state as `skip`** | `basisDefined` + `runOn?` returning `Option` — refuse, don't default |
| unbound variable → `0` | `X (var "typoo")` silently flipped **qubit 0** | `freeVars` + `wellScoped` |
| unsupplied table symbol → `0` | `NoSuchTable[7]` evaluated to `0` | `tableSyms` + `wellScoped` |
| `reverse` is a no-op on an un-expanded `call` | `reverse (call g) == call g` | `reverseOk` (requires `noCall`) |

The scoping one matters most for this project's actual purpose: a frozen, hashed program whose
digest faithfully records a **typo** is worse than no digest at all. Both headline programs and
all 24 gadget bodies now pass `wellScoped`.

**One more, minor but sharp: `⨾` is right-associative, the repo's gadgets are left-associated.**
`a ⨾ b ⨾ c` is `seq a (seq b c)`, but the repo builds `seq (seq a b) c`. Gate *order* is not
enough to match a repo term — the `seq` *tree* must match too. Worth either flipping the fixity
or adding an explicit left-assoc form, since every hand-transcribed gadget hits this.

### Summary table

### FINAL DESIGN — the minimal core

The accumulated fixes were then **cut back** on the governing principle that *a program is just
a concrete quantum circuit plus measurement-based classical feedback, expressed
parametrically*. Nothing in the syntax may be specific to QROM, windowed arithmetic, RNS or
coset representations — those are circuits, and they belong in the gadget library.

```
parameters   GExpr = var | lit | + - * / ^ mod | name[i]
gates        X q | CX a b | CCX a b c          -- reversible leaves (= the repo's Gate IR)
             H q | Rz q k                      -- the quantum extension (phase -π/2^k)
measurement  measure q c                       -- measure qubit q INTO classical bit c
control      ctrl q body                       -- quantum control
             cif  c body                       -- classical feedback
structure    skip | seq | ite | forRange | call | embed
```

Fourteen constructors, one expression type, **no escape hatch**.

> **Merge correction (2026-07-25).** The paragraph below records what the FORK deleted. Three
> of those four deletions were reversed when the fork was merged back into `GateLang`: `prim`,
> `GPred` and `forRangeH` (plus `forRangeDown`) are all present in the one live language, which
> has **18** constructors. Only `sumRange` stayed deleted (`GExpr.idx` + an `ArrEnv` subsumes
> it). `prim` is nevertheless not an escape hatch: every guard refuses it.

**What the fork deleted.** `prim` (an opaque unitary is a circuit somebody declined to write, and
it silently costs zero); `GPred` as a type (`ite` branches on a `GExpr` being nonzero, and
`testBit c b` is the arithmetic `(c / 2^b) mod 2`); `sumRange` (once a parameter can be an
array, a prefix sum is just another array the environment supplies); `forRangeH` (it existed
only to match a head-first `seq` tree — recoverable later as a flag, not a constructor).

**What became derived rather than primitive.**

```
CZ a b        =  ctrl a (Rz b 0)                Z q  =  Rz q 0
cphase a b k  =  ctrl a (Rz b k)
mz q c        =  measure q c ; cif c (X q)      -- measure-and-reset is now a GADGET
```

`mz` is the important one: Gidney's measured uncompute physically *is* "measure, then apply a
Clifford fixup conditioned on the outcome". The old `EGate.mz`, which always resets, was an
approximation of that; here the faithful version is the definition and the reset is a
consequence.

**The five ex-`prim`s, now ordinary gadgets:** `npar_H` → a loop of `H`; `measure_phase` → a
loop of `measure`; `phaseup` → an AND ladder with CZ leaves; `cosetPrep` → Hadamards on the
runway band plus a controlled modular offset; and `QFTinv` → `scIQFT`, which instantiates to
exactly the Griffiths–Niu circuit:

```
H(2) ; measure(2)→c[2]
if c[2]: Rz(1,-π/2^1) ; H(1) ; measure(1)→c[1]
if c[1]: Rz(0,-π/2^1) ; if c[2]: Rz(0,-π/2^2) ; H(0) ; measure(0)→c[0]
```

Only expressible because `measure`/`cif` are in the core — which is why deferring classical
feedback (the old C5) was the wrong call.

**Status: 14/14 checks pass, ~2 s build.** All 29 gadgets and both programs are `wellScoped`;
both instantiate to call-free concrete circuits; the closed-form counts still come out right
(adder = n Toffoli, QROM = 2^d − 1, scIQFT = w(w−1)/2 rotations); `reverse ∘ compute = id`
fuzzes clean over 200 inputs at 50 wires.

### THE WELD — is the extracted program the repo's actual circuit?

Matching a paper's published counts is weak evidence. The bar applied in
[GidneyWeld.lean](GidneyWeld.lean) is that the instantiated program must be the **same circuit**
as the object the repo defines and proves things about — same gates, same indices, same order.

**How identity is decided.** A circuit's identity is its gate *sequence*. `seq` association is
not part of it (`(a;b);c` and `a;(b;c)` are the same circuit; the repo just uses whatever its
recursion produced) and `Gate.I` is padding. So both sides flatten to a canonical `List Instr`
and are compared with `==`. One normalization is applied, and it is an unfolding of a
definition, not a fudge: the repo's `EGate.mz q` and our `measure q c ; cif c (X q)` are the
same operation and both canonicalize to `Instr.mz q`.

**Result — 21/21 gadget instances identical, gate for gate:**

| Our gadget | Repo object | Gates |
|---|---|---|
| `copyWindowTo` ×2 | `RealModexpPerWindow.copyWindowTo` | 3, 6 |
| `cxCascade` (stride 3→1) | `WindowedCircuit.cxCascade` | 5 |
| `gidneyForward` n=5/12/24 | `gidney_adder_forward_faithful_full` | 17, 45, 93 |
| `finalCxCascade` n=9 | `gidney_final_cx_cascade` | 9 |
| **`gidneyAddMeasured` n=6/16/32** | **`gidneyAdderMeasured`** | **48, 138, 282** |
| **`unaryQROM` d=3/5** | **`unaryQROMAt`** | **43, 188** |
| **`unaryQROM` d=4, stride 2** | **`unaryQROMAt (addendIdx 0)`** | **92** |
| `cuccaroAdder` n=6/13 | `cuccaro_n_bit_adder_full` | 36, 78 |
| **`relocAdder` n=5/12** | **`relocatedAdderCircuit`** | **30, 72** |
| **`babbushLookupAdd` ×2** | **`babbushLookupAddAt`** | **78, 134** |
| **`gidneyModAddFixup` ×2** | **`gidneyModAddFixup`** | **110, 172** |
| **`contigWindowAddStep` ×2** | **`contigWindowAddStep`** | **91, 156** |
| `contigCompressStep` | `contigCompressStep` | 72 |
| **`rowLoop2` ×2 (WHOLE ROW)** | **`rowLoop2Contig`** | **320, 784** |
| **`rowLoop1` ×2 (WHOLE ROW)** | **`rowLoop1Contig`** | **368, 468** |
| `lookupReadAt` ×2 | `WindowedCircuit.lookupReadAt` | 31, 87 |
| `copyWindowStrided` | `copyWindow` | 4 |
| `lookupAddAt` | `lookupAddAtOf cuccaroAdder` | 86 |
| `windowStep` | `windowStepOf cuccaroAdder` | 92 |
| **`windowedMul` ×2 (GE2021 CORE)** | **`windowedMulOf cuccaroAdder`** | **176, 438** |

| `oneHotRead` ×2 | `SplitPhaseFixup.oneHotRead` | 19, 43 |
| **`phaseup` ×2 (Berry)** | **`splitPhaseLookupSkeleton`** | **73, 121** |
| `expWindowStep` | `expWindowStepOf cuccaroAdder` | 480 |
| **`expWindowPass` (GE2021)** | **`expWindowPassOf cuccaroAdder`** | **896** |

| `accYSwapG` | `accYSwap cuccaroAdder` | 12 |
| `expWindowInPlace` k=0/1 | `expWindowInPlaceOf cuccaroAdder` | 1852, 1852 |
| **`windowedExpInPlace` (GE2021 MODEXP)** | **`windowedExpInPlaceQ cuccaroAdder`** | **3704** |
| **`reverse (rowLoop2)` ×2** | **`unloop2Contig`** | **320, 784** |
| `contigReduceGate` | `contigReduceGate` | 46 |
| `contigLookupSubStep` | `contigLookupSubStep` | 150 |
| **`rowLoop4` (WHOLE ROW)** | **`rowLoop4Contig`** | **462** |

Two results worth calling out. **`windowedExpInPlaceQ` is GE2021's complete quantum-selected
windowed modular exponentiation** — the nE-fold chain of (forward pass ; accumulator↔y swap ;
uncompute pass), with round `k` using constants `g^((2^wE)^k)` — and it is byte-identical at
3704 gates. And `unloop2Contig` is literally `Gate.reverse (rowLoop2Contig …)`, so welding it
tests our `Circ.reverse` (C6) against the repo's own reverse on a real 320-gate row — an
independent check that no hand-written example would give.

`phaseup` was the last gadget that was still *my own construction* rather than a transcription;
it is now the repo's `oneHotRead ; phaseWalkSkeleton ; oneHotRead` (a Gray-code walk over the
high address levels, a CZ-leaf phase walk over the low ones), and it matches exactly. That
removes the last "my version of the idea" from the library.

GE2021 uses a *different* QROM from Gidney 2025 — `lookupReadAt` enumerates all `2^w` address
values with X-flip masks and a prefix-AND cascade, rather than walking a binary AND tree — so it
is a separate gadget, and it matches too. With `windowedMulOf` welded, GE2021's windowed
arithmetic core is byte-identical, as are Gidney-2025's loop1 and loop2 rows.

The bolded rows are the load-bearing ones. The measured Gidney adder and the Babbush QROM are
the shared core of *both* papers; `babbushLookupAdd` is GE2021's read·add·release; and
`gidneyModAddFixup` + `contigWindowAddStep` are Gidney-2025's loop2/loop4 body and its complete
loop1 window step.

`relocAdder` is worth singling out. The repo *derives* that circuit by relabelling the
interleaved Cuccaro adder through a permutation `relocate accBase addBase n` (nested
conditionals and divisions). Rather than add conditional index expressions to the language, the
gadget is written directly in the layout the permutation computes — accumulator at `accBase+k`,
addend at `addBase+k`, carry-in relocated to `addBase+n` — using a compile-time `ite` on the
loop variable for the `k = 0` boundary. The two coincide exactly, which confirms the layout
reading was right and means no language extension was needed.

**C11 — a real LANGUAGE bug the weld caught: variable capture.** `rowLoop1` binds `j` and passes
`j * 2^w` as the per-window table offset; the QROM gadget it calls *also* binds `j` for its leaf
loop. Naive substitution let the inner binder capture the caller's `j`, so **every window read
window 0's lookup table**. The circuit stayed well-typed, well-scoped, and had a plausible gate
count — our fold came out at exactly `91 × 4 = 364` gates against the repo's 368, and only the
gate-by-gate comparison exposed it.

The old `Gadgets.lean` relies on a *naming convention* for hygiene ("gadget bodies bind only
`k`,`b`,`w`,`s`,`r`; callers bind `j`"), which is exactly the kind of unchecked invariant this
review has been eliminating. The fix is structural: `instantiate` now resolves call arguments to
**literals** before substituting. Its environment is concrete, so every argument can be
evaluated on the spot and no free variable ever crosses into a callee — capture becomes
impossible rather than merely unlikely. (`expand`/`expandE`, which run without an environment,
remain convention-based and should not be used on nested loops.) A regression test is in
`GidneyPrograms.lean` (C11).

**Two real transcription bugs the weld caught** (neither was visible from counts, and both are
exactly what this check exists for):

1. **Leaf CNOT order.** The repo's `cx_gates_from_indices` is
   `tgt :: xs => seq (recurse xs) (CX ctrl tgt)`, i.e. it emits the index list **back to
   front**. We emitted ascending. Those CNOTs share a control and hit distinct targets, so they
   commute — semantically identical, syntactically not.
2. **Seq association.** `⨾` is right-associative; the repo's hand-built cells are
   left-associated. Gate order alone does not match a repo term.

**One language feature was genuinely required:** a position *stride* on the QROM. The repo's
`pos` is an arbitrary position map, and the Cuccaro addend layout is `q + 2j + 2` — stride 2,
not 1. `embed` handles relocation but not re-striding.

**Numerical correctness — by fuzzing, never enumeration (4/4):** the adder computes
`(a+b) mod 2^n` with the read register restored and every carry returned clean (200 draws at
n=10, 100 at n=24); the QROM writes `T[addr]`, restores the address and returns ancillas clean
(200 sampled addresses at d=5), and does nothing when its control is 0.

**A finding about the repo itself:** we do *not* fuzz against `EGate.applyNat`/`Gate.applyNat`,
because the repo's own evaluators have exactly the exponential-closure defect found in our
first attempt (`seq a b => applyNat b (applyNat a f)` re-evaluates an unshared thunk on every
wire read). They cannot be executed at any interesting width — which is presumably why these
objects have never been numerically exercised. Syntactic identity plus the repo's existing
proofs is what carries correctness across; the fuzzing is the independent sanity check.

### PAPER FAITHFULNESS — checked against the sources, and both were wrong

Reading `Library/2505.15917` and `Library/1905.09749` (LaTeX + reference Python) showed that the
welds were strong at gadget level while **both top-level programs had the wrong structure**.

**Gidney 2025 — wrong control flow.** The paper's own `detailed_example_code.py::approx_modexp`
nests the six stages *inside* the loop over RNS primes, then does a final `loop1` uncompute, a
`Q_dlog.del_by_equal_to(0)`, and a deferred phase-correction sweep. The old program had them as
sequential top-level rows (all loop1s, then all loop2s, …) and omitted the tail entirely. That
shape came from `RealModexpCircuit.lean`, whose docstring says it is sequenced over the paper's
**cost table** (`tbl:subroutine-tallies`) — a *resource* object, not the control flow. The repo's
faithful object is `perPrimeBodyEGate`. Now restructured to match both.

**GE2021 — wrong schedule.** `main.tex:528` says the QFT is "implemented semi-classically and
**interleaved with** the controlled modular multiplications", `:1013` that exponent qubits are
"phased according to measurements on previous exponent qubits", and `:572`/`:608` that they are
**recycled** so only O(lg n) are live. The old program did `hadamards ; rounds ; scIQFT ; scIQFT`
— a trailing QFT over the full register, which misrepresents the 20M-qubit claim, since the
recycling is exactly what buys it. Now restructured: one recycled wire per register, and per
exponent bit `H ; controlled multiply ; phase from already-measured bits ; H ; measure`.

### C12 — `reverse` must be a CONSTRUCTOR, not a function (reversing C6)

Restructuring exposed a language defect. `Circ.reverse` cannot descend into an un-expanded
`call`, so `Circ.reverse (call "rowLoop3" …)` silently returns the **forward** circuit. The
restructured Gidney-2025 program therefore had `unloop3`/`unloop2` as *duplicates* of
`loop3`/`loop2` — and it typechecked, stayed well-scoped, and rendered plausibly. Only reading
the rendered output caught it.

C6 chose a function over a constructor on the grounds that a function "needs no new semantics".
That was wrong: **reversal has to happen after inlining**, which only a constructor can express.
Fixed by adding `Circ.inv`, whose `instantiate` case inlines the body *first* and reverses the
result. `inv` carries no meaning until instantiated — exactly like `call` — so `noCall` now
rejects both, and "instantiates to a call-free circuit" is the single checkable statement that a
program is ready to run, lower or count.

### THE COMPOSITE WELD — Gidney 2025's per-prime body is the Lean object

`perPrimeBodyEGate` is the repo term that *is* the paper's `for i in range(len(periods))` loop
body. It now welds: **1300 gates, identical**, on top of the six stage welds

| Stage | Repo object | Gates |
|---|---|---|
| loop1 | `rowLoop1Contig` | 368, 468 |
| loop2 | `rowLoop2Contig` | 320, 784 |
| loop3 | `rowLoop3QuantumModPE` | 458, 4424 |
| loop4 | `rowLoop4Contig` | 462 |
| unloop3 | `unloop3Contig` | 7720 |
| unloop2 | `unloop2Contig` | 320, 784 |
| **composite** | **`perPrimeBodyEGate`** | **1300** |

Two things had to be fixed to get there, and both are the kind of error only a gate-by-gate
comparison finds:

* **One array, three table families.** Every gadget reads a single array `T`, while the body
  uses loop1's `Tfam`, loop3's `wTfwd`/`wTinv` and loop4's `Tf` at once. Solved by giving each
  row a table BASE so one flat array covers all three over disjoint ranges.
* **loop3's exponent register is `Q_dlog`.** `perPrimeBodyEGate` passes `dlogBase` as loop3's
  `eBase` — matching the paper's `loop3(Q_dlog=Q_compressed, …)`. I had wired a separate
  register; the weld failed at gate 63 with `CX 60 3` vs `CX 0 3` and pinned it exactly.

`unloop3` deserves a note of its own: `unloop3Contig = Gate.reverse (rowLoop3Rev …)`, so welding
it tests `Circ.inv` against the repo's own `Gate.reverse` on a 7720-gate object. It also forced a
correction — `unloop3` reverses the *reversible twin* (four full reads), not the measured object
(two reads + two measure-clears). Comparing against the measured one failed at 4488 vs 7720.

**A methodology note worth recording.** For several cycles the composite reported `ours = 0`
against `repo = 1300`. The cause was not the circuit: I had been checking `GidneyPrograms.lean`
with `lake env lean`, which type-checks but does **not** write the `.olean`, so the weld file was
linking a stale gadget list in which the new gadget did not exist. Everything typechecked and
every other guard passed. Worth remembering that a green check on a stale artifact looks exactly
like a green check.

### CORRECTION — the quantum IR *can* be welded, by proof

I claimed repeatedly that the repo's quantum IR "cannot be numerically welded" because its gates
are noncomputable. **That was wrong**, and the distinction I missed is basic:

* `noncomputable` blocks `#eval` — compilation to executable code.
* It does **not** block the **kernel** from checking term equality. `rfl` works on
  noncomputable terms, real angles included, provided both sides reduce to the same term.

So the barrier was never noncomputability; it was that I only reached for `#eval`. Welding by
`rfl` is in fact *stronger* than the `#eval`-based welds — a kernel-checked proof rather than a
runtime comparison.

[SemiClassicalWeld.lean](SemiClassicalWeld.lean) does it. Our `cif c (Rz q k)` lowers to
`Com.meas c (embedU (Rz (-(π/2^k)) q)) cskip`, which is literally the repo's `scCPhase`; and
`measure q c` lowers to `Com.meas q cskip cskip = BaseCom.measure q`. Five theorems, all `by rfl`,
all resting on `[propext, Classical.choice, Quot.sound]`:

| Theorem | Repo target |
|---|---|
| `scLadder_w3_k1` | `scLadderAt 8 0 3 1` |
| `scStage_w3_k1` | `scStageAt 8 0 3 1` |
| **`scCountdown_w3`** | **`semiClassicalCountdownAt 8 0 3 3`** |
| **`scCountdown_w4_base2`** | **`semiClassicalCountdownAt 12 2 4 4`** |
| **`scCountdown_w5`** | **`semiClassicalCountdownAt 16 0 5 5`** |

The one real constraint is association, not computability: `rfl` needs the `seq` trees to match,
so the gadgets mirror the repo's shape exactly — its countdown recurses head-first, its ladder
folds left from `cskip`. That is the same lesson as the reversible welds, where `⨾` being
right-associative had to be worked around.

**Consequence for the GE2021 gap.** The interleaved recycled circuit is built from exactly these
stages, so it is weldable stage-by-stage against the repo's semi-classical QFT after all — the
"nothing to weld to" claim held only for the *composed* top-level object, not for its parts.

### FINAL STATE — six modules, 93 build-enforcing guards, 0 errors

| Layer | Status |
|---|---|
| 54 gadget/row instances | **welded** — gate-for-gate identical to the repo |
| Gidney 2025 per-prime body | **welded** — `perPrimeBodyEGate`, 1300 gates |
| Gidney 2025 whole program | **defined by us** (`gidney2025Circuit`) — no faithful repo object exists |
| GE2021 gadgets incl. full modexp | **welded** — through `windowedExpInPlaceQ`, 3704 gates |
| GE2021 top level | **defined by us** (`ge2021InterleavedCircuit`) — no repo object exists |
| Coset prep from \|0…0⟩ | **defined by us** — O(bits²) instead of the repo's 2^(cm+rest) |

The two "defined by us" rows are not unfinished welds. In both cases the object does not exist
in Lean, and the evidence is specific rather than an impression:

* **GE2021's interleaved recycled QFT** — the repo formalizes the coherent/trailing form plus
  separate deferral-equivalence theorems. There is no single circuit.
* **Gidney 2025's over-primes fold** — nothing in the repo folds `perPrimeBodyEGate` over the
  primes (searched repo-wide). The fold that does exist, `perPrimeBodyFullRevFold`, is
  `seqAllG ((List.range P).map (fun _ => perPrimeBodyFullRev …))` — note `fun _ =>`: **the same
  body every iteration**. The paper's loop varies the prime each time (`p = conf.periods[i]`,
  and loop2/loop3/loop4 all depend on it), so that fold is a structural/resource object, not the
  algorithm. It is also the reversible twin, not the measured circuit.

`Gidney2025Circuit.lean` carries a guard for exactly the property that fold lacks: instantiating
the per-prime body at two loop indices yields **different circuits**, because `Pf` supplies a
different modulus each time.

### SUPPLYING LEAN AN OBJECT IT LACKED — GE2021's interleaved recycled circuit

Welding could not reach GE2021's top level because the repo has no circuit for the interleaved,
recycled semi-classical QFT: it formalizes the coherent/trailing-QFT form plus separate
equivalence theorems. Since the recycling is what buys the ~20M-qubit figure, the paper-faithful
object was simply missing. So instead of checking against Lean, the program layer now *supplies*
Lean the object.

**The blocker was the target IR.** `Circ.toGate?` aims at `Gate` = X/CX/CCX, so it refuses
`H`, `Rz`, `measure`, `cif` — exactly what this circuit is made of. The fix is a richer target,
and the repo already has one:

```
UCom : seq | app1 | app2 | app3          -- carries H, Rz, CNOT
Com  : cskip | useq | embedU | meas      -- meas n c₁ c₂ : measure wire n, run c₁ if 1 else c₂
```

`Com.meas` is measurement *with* classical branching, so `measure`/`cif` lower directly and the
derived `mz q c` becomes `Com.meas q (X q) cskip` — measure-and-reset written as what it
physically is. [GateLangLower.lean](GateLangLower.lean) implements `Circ.toBaseCom`;
[GE2021Circuit.lean](GE2021Circuit.lean) defines `ge2021InterleavedCircuit` through it.

One convention is load-bearing and stated in the file: `Com.meas` *fuses* measurement with its
use, while our `measure q c` stores an outcome for arbitrary later use. We lower
`cif c body ↦ Com.meas c body cskip`, identifying a classical slot with the wire it came from.
Sound because measuring an already-collapsed wire is idempotent.

**A hard limit, and it is the repo's, not ours.** Every gate in the target is *noncomputable* —
`BaseUCom.H`/`X`/`Rz`/`CNOT` live in a `noncomputable section` (Core/QuantumGate.lean:71-204)
because they carry real angles, and `Gate.toUCom` is a `noncomputable def`. **The lowered form
therefore cannot be `#eval`-ed, flattened, or numerically welded at all.** Claims about it must
be proved, not evaluated. That is exactly why the reversible fragment was the part the weld
could check by evaluation, and it is worth knowing before anyone plans to validate quantum-IR
circuits numerically.

What *is* checked (5 guards, on the source program, which is computable): it instantiates
call-free; it is in `toBaseCom`'s domain; it is **refused** by `toGate?` — the direct evidence
that this is the circuit the reversible target cannot express; and it has the Griffiths–Niu
profile, `b(b-1)/2` classically-controlled rotations per `b`-bit register with one measurement
per exponent bit.

### THE PREP GAP — what writing the program down actually found

The sharpest result of this exercise is not a weld; it is a gap the weld exposed. GE2021 needs a
coset/runway-prepared input, and the honest requirement is that it be an explicit circuit from
|0…0⟩ whose cost enters the ledger.

**The circuit exists.** `cosetStatePrep : BaseUCom (prepDim cm rest)` is a real circuit, and
`ehTwoBaseAtMulInitGateWithScratch` is a from-|0…0⟩ init circuit used by the physical capstone
`ge2021_realCircuit_multiRun_separating_end_to_end_phys`. So "starts from all zeros" is genuinely
satisfied at the correctness level.

**But its gate content is generic permutation synthesis:**

```lean
noncomputable def permGate (reg) (σ : Equiv.Perm (Fin (2 ^ reg.length))) (anc) : Gate :=
  permGateOfList reg ((Equiv.Perm.swapFactors σ⁻¹).val.map permToPair) anc
```

`Equiv.Perm.swapFactors` yields up to `2^(cm+rest) − 1` transpositions — ~2^2048 gates at GE2021
scale. It is `noncomputable` (`permToPair` uses `Classical.choose`), so it cannot be emitted or
evaluated. The only facts proven about the factorization are `IsSwap` and `prod = σ⁻¹`; its
LENGTH is never bounded. And no resource theorem for it exists anywhere — no `tcount`/`toffoli`
lemma on `permGate`/`cosetStatePrep`/`prepGate`, and no prep term in the GE2021 ledger (the
2.58e9 headline rides the *oracle*).

**Why that combination is the dangerous one.** Because the prep is correct-but-exponential, the
*correctness* capstone is entirely sound — it really does start from |0…0⟩ — while the
*resource* claim silently omits a stage that, as formalized, would dominate every other term by
~2^2000. A proof-only view cannot see this; you only notice when forced to emit gates.

**The fix, built here.** `cosetState dim N cm k = (1/√2^cm) Σ_{j<2^cm} |k + j·N⟩` is an in-place
affine map, and RSA's `N` is odd hence invertible mod `2^bits`, so the repo's own
compute ; swap ; uncompute-with-inverse pattern applies:

```
cosetPrepFromZero  =  H^cm on the low wires        -- Σ_j |j⟩
                   ;  in-place multiply by N       -- Σ_j |j·N⟩
                   ;  add the constant k           -- Σ_j |k + j·N⟩
```

Built from already-welded gadgets (`hadamards`, `cPrepMasked`/`cPrepConst`, `relocAdder`,
`accYSwapG`). Costs read off its own AST:

| Parameters | Toffoli | Clifford | vs. `permGate` |
|---|---|---|---|
| bits=12, cm=4 | 600 | 1378 | ≤ 2^(cm+rest) − 1 transpositions |
| bits=20, cm=6 | 1640 | 3620 | — |

i.e. **O(bits²) instead of 2^bits**, and its arithmetic is fuzz-verified (`k + j·N mod 2^8`
over 40 values, 0 mismatches).

**Honest scope.** This is the *standard* construction, written to hit the repo's own
`cosetState` definition. It is deliberately NOT welded to a repo object — there is no efficient
prep in the repo to weld it to, which is the gap. Confirming it is GE2021's exact prep circuit
needs the paper's text, which I have not checked.

### Historical: the defect list that produced the design

| # | Addition | GE2021 | G2025 | Status |
|---|---|---|---|---|
| C9 | executable `run` (`applyNat` is `2^n`) | blocking for ANY test | blocking | **done** |
| C0 | fix/guard `toGate` on `ctrl` | soundness | soundness | **done** (`toGate?`) |
| C1 | `GExpr.app1/app2` table symbols | needed (`wX`,`wY`) | **blocking** (`Pf`,`Cf`,`T`) | **done** |
| C2 | `GExpr.sumRange` | **blocking** (`prefixW`) | — | **done** |
| C7 | `ite`-pruning expansion | blocking (QROM) | blocking (QROM) | **done** (`expandE`) |
| C8 | `instantiate` (unroll + resolve) | blocking (symbolic depth) | blocking | **done** |
| C6 | `Circ.reverse` | big win | big win | **done** (function) |
| C3 | `GPred.lt` | needed | needed | **done** |
| C4 | phase gates + `cost` | needed (scIQFT) | partial (phaseup still `prim`) | **done** |
| C10 | no silent defaults (`wellScoped`, `runOn?`, `reverseOk`) | required to freeze | required to freeze | **done** |
| C5 | classical feedforward | avoidable | avoidable | **deferred, by design** |

### Is the primitive layer well defined?

**Yes for the reversible + measured fragment; deliberately partial above it — and now the
partiality is *checkable* rather than silent.** Precisely:

- **Fully defined, and consistent across all five denotations** (`applyNat`, `run`, `toGate?`,
  `cost`, `reverse`): `skip`, `X`, `CX`, `CCX`, `mz`, `seq`, `ctrl`, `embed`, `ite`, `forRange`,
  `forRangeH`. `mz` matches the repo's `EGate.mz` (measure-and-reset), which is a *modelling*
  choice valid exactly when the measured wire is an uncomputation — worth stating, not a defect.
- **Syntax + cost + rendering defined, dynamics NOT defined**: `H`, `CZ`, `cphase`, `prim`.
  These have no basis-state meaning, so `runOn?` now returns `none` on them rather than the
  identity. A matrix/Born denotation is the missing layer; until it exists, `cphase`'s
  `-π/2^k` convention is documentation, not a definition.
- **`prim` is a named hole.** `basisDefined` rejects it, `toGate?` rejects it, and `cost` counts
  it in `prims` so it can never read as a silent zero — but there is still no `PrimDef` registry
  binding a prim to a declared cost and denotation. **That is the main remaining gap**, and it
  is what `phaseup` currently rides on (`prims=4` in the Gidney-2025 tally).
- **`forRange`/`forRangeH` are dynamically identical**, differing only in the `seq` tree
  `toGate?` builds. Intentional (it matches the repo's two recursion idioms), but it does mean
  two constructors share one dynamics.

### What the implementation actually demonstrates

`GateLang.lean` + `GidneyPrograms.lean` build in ~7 s and all 13 checks pass. The load-bearing
ones are the *closed-form counts*, read off our own AST and matching the published/proven values:

| Gadget | Our AST | Expected | Source |
|---|---|---|---|
| Gidney measured adder | `t(8)=56, t(16)=112, t(32)=224` → **n Toffoli** | `n` | halved vs reversible; repo proves the measured reverse is Toffoli-free |
| Babbush unary QROM | `d=2→3, d=4→15, d=6→63` → **2^d − 1 Toffoli** | `2^d − 1` | repo's `tcount_unaryQROMAt = 7·(2^d − 1)` |
| Semi-classical IQFT | `w=5→10, w=8→28` → **w(w−1)/2 rotations**, `w` H, `w` meas | `w(w−1)/2` | the phase ladder |

Getting all three right is meaningful evidence the transcription is structurally faithful
rather than merely well-typed — a mis-shaped carry chain or lookup tree would miss them.

**Honest scope.** These are counts on *our* AST against known closed forms; they are NOT a weld
to the repo's `Gate`/`EGate` objects. A first pass at that (`rfl` theorems against
`copyWindowTo`, `cxCascade`, `gidney_adder_bit_step_*`, `gidney_final_cx_cascade`) did prove,
but pulling in the audit tree made the file expensive to build, so it is deliberately out of
scope here — that weld is the separate, larger exercise. Also still open: `phaseup` remains a
`prim` (it needs CZ leaves to be counted properly — it shows up as `prims=4`, flagged rather
than silently zero), and `Circ.reverse` does not reverse *inside* an un-expanded `call`, so
uncompute rows must be reversed after instantiation.

### C8. Overall assessment

**The language is well designed and the core bet is right.** Three things it got genuinely right, which
I confirmed against the real objects rather than assuming:

1. `forRange` (accumulate) vs `forRangeH` (head-first) is not over-engineering — it matches the two
   distinct recursion idioms the repo actually uses (`seqAll`/`foldl` vs the QROM tree and
   `gidneyMeasFullReverse`), so loop bodies transcribe without reassociation lemmas.
2. `mz` matching `EGate.mz` means **measured uncompute — the hard part of both papers — is already
   expressible**. That is the deep result here.
3. The **`.embed off body`** constructor (added mid-review) is the right call — a first-class
   `Gate.shift` means a gadget is written once at base 0 and placed anywhere, which is exactly what
   the relocated adders (`relocatedAdderCircuit`, `unaryQROMAt`'s `pos` map) and Gidney 2025's
   `k * 256`-strided rows need. It also removes the `off` parameter from most gadget signatures.
   One caveat worth checking as it beds in: `unaryQROMAt`'s `pos` is an arbitrary *position map*
   (`addendIdx q = q + 2j + 2`, a stride-2 interleave), not a uniform `+off` shift, so `embed` covers
   relocation but **not** re-striding — the stride still has to come from the index arithmetic in the
   gadget body.

**What I would change before Phase 1A freezes anything:** C0 (the `ctrl`/`toGate` disagreement) is a
correctness issue and should be fixed or explicitly walled off now. C1 + C2 are small, mechanical, and
they are the difference between "vanilla only" and "covers the corpus" — and per the architecture review,
widening the language *now* is zero-migration-cost, whereas widening it after the `AlgorithmManifest` is
CODEOWNERS-frozen is the most expensive change class in the plan.

**One scoping caveat, stated honestly:** Part B's gadget bodies are transcribed at the granularity the
repo defines them; I did not expand `phaseupSkeleton`'s CZ walk or `addConstMeasured` to elementary
gates, because C4 blocks the former and the latter is a mechanical clone of Part A's adder. Neither
affects the verdict — both are *below* the constructs that block.
