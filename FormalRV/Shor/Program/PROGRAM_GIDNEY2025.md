# Gidney 2025 (arXiv:2505.15917) — the parametric program, for review

Source of truth: [GidneyPrograms.lean](GidneyPrograms.lean), definition `gidney2025Program`
plus the gadgets it reaches. **Every program listing in this file was printed by
`Circ.prettyG` from those Lean definitions**, not written by hand. To regenerate, dump
`gidney2025Program` and the transitive closure of its `call`s through `Circ.renderG`.

Verdict up front: this program is welded to the repo's composed object and the weld is
falsification-tested. The known gap is in the repo's object, not in this program. See
[§5](#5-what-to-attack).

---

## 1. The syntax — BNF

Transcribed from the two `inductive`s in [GateLang.lean:64-148](GateLang.lean#L64-L148).
Check it against the source; there is no third inductive and no escape hatch.

```bnf
; ---- parameter expressions (compile-time; all Nat, all total) -------------
<gexpr> ::= <ident>                       ; var    — loop binder or program parameter
          | <nat>                         ; lit
          | <gexpr> "+" <gexpr>           ; add
          | <gexpr> "-" <gexpr>           ; sub    — TRUNCATED Nat subtraction
          | <gexpr> "·" <gexpr>           ; mul
          | <gexpr> "/" <gexpr>           ; div    — Nat division, x/0 = 0
          | <gexpr> "^" "(" <gexpr> ")"   ; pow
          | <gexpr> "mod" <gexpr>         ; mod    — x mod 0 = x
          | <ident> "[" <gexpr> "]"       ; idx    — ARRAY-valued parameter

; ---- circuits (14 constructors) -----------------------------------------
<circ>  ::= "skip"                                        ; skip
          | "X"   "(" <gexpr> ")"                         ; X
          | "CX"  "(" <gexpr> "," <gexpr> ")"             ; CX
          | "CCX" "(" <gexpr> "," <gexpr> "," <gexpr> ")" ; CCX
          | "H"   "(" <gexpr> ")"                         ; H
          | "Rz"  "(" <gexpr> "," "-π/2^" <gexpr> ")"     ; Rz q k — phase −π/2^k on |1⟩
          | "measure" "(" <gexpr> ")" "→" "c[" <gexpr> "]"; measure q c
          | "if" "c[" <gexpr> "]" ":" <circ>              ; cif    — CLASSICAL feedback
          | "controlled by qubit" <gexpr> ":" <circ>      ; ctrl   — QUANTUM control
          | "embed at +" <gexpr> ":" <circ>               ; embed  — shift all qubit indices
          | "if" <gexpr> ("≠"|"=") "0" ":" <circ> ["else" ":" <circ>]  ; ite — COMPILE-TIME
          | <circ> <circ>                                 ; seq (infixr ⨾)
          | "for" <ident> "in" <gexpr> "..<" <gexpr> "do" <circ>       ; forRange
          | <ident> "(" [<gexpr> {"," <gexpr>}] ")"       ; call   — gadget macro
          | "reverse" ":" <circ>                          ; inv

<gadget> ::= "gadget" <ident> "(" [<ident> {"," <ident>}] ")" <circ>
```

Derived, **not** constructors ([GateLang.lean:153-164](GateLang.lean#L153-L164)):
`Z q = Rz q 0` · `CZ a b = ctrl a (Rz b 0)` · `cphase a b k = ctrl a (Rz b k)` ·
`cphaseC c b k = cif c (Rz b k)` · `mz q c = measure q c ⨾ cif c (X q)`.

### Notes that matter when reading the listings

- **`ite` is compile-time.** Its condition is a `<gexpr>`, evaluated during `instantiate`.
  It is *not* a quantum or classical branch — it is how a gadget specialises on `k = 0` vs
  `k ≠ 0`. Only `cif` is runtime feedback.
- **`sub` is truncated.** `3 - 5 = 0`. Every `n-1-k` in the listings relies on this.
- **`inv` must be a constructor.** Reversal has to happen *after* a `call` is inlined;
  a structural `reverse` cannot descend into an un-expanded `call` and would silently return
  the forward circuit. This was found by welding `unloop2`/`unloop3`.
- **Arrays (`idx`) are how tables enter.** `T[·]` is the QROM contents, `Pf[·]` the RNS
  primes. They come from an `ArrEnv` supplied at instantiation, so the program is parametric
  in the tables rather than baking them in.

### How each construct becomes a repo object

From [GateLangLower.lean:62-105](GateLangLower.lean#L62-L105). This is the whole attack
surface for "is the lowering cheating":

| `Circ` | lowers to |
|---|---|
| `X q` | `Com.embedU (BaseUCom.X q)` |
| `CX a b` | `Com.embedU (BaseUCom.CNOT a b)` |
| `CCX a b c` | `Com.embedU (Gate.toUCom dim (Gate.CCX a b c))` |
| `H q` | `Com.embedU (BaseUCom.H q)` |
| `Rz q k` | `Com.embedU (BaseUCom.Rz (-(π / 2^k)) q)` |
| `measure q _` | `Com.meas q cskip cskip` |
| `cif c b` | `Com.meas c b' cskip` |
| `ctrl q b` | `toGate? b` → `Gate.ctrlBy q` → `embedU (toUCom …)`, **or `none`** |
| `seq a b` | `Com.useq a' b'` |
| `forRange` | `List.foldl` of `Com.useq`, seeded `Com.cskip` — folds **LEFT** |
| `call`, `inv` | `none` (must be instantiated first) |

⚠ **`toBaseCom!` is total via `.getD Com.cskip`.** If lowering returns `none`, the result is
the EMPTY circuit, silently. This program is `ctrlFree`, so `toBaseCom` never fails on it —
but see [PROGRAM_GE2021.md](PROGRAM_GE2021.md), where that fallback did fire and produced a
vacuous definition.

---

## 2. The top-level program

```
for i in 0 ..< P do
  perPrimeBody(w1=w1, reg=reg, dlogBase=dlogBase, addBase=addBase, ancBase=ancBase,
               addrBase=addrBase, yBase=yBase, numWin1=numWin1, tBase1=tBase1, nlow=nlow,
               p=Pf[i],
               w3=w3, bits3=reg, numWin3=numWin3, numExpWin3=numExpWin3, eBase3=dlogBase,
               tSize3=tSize3, tBase3=tBase3,
               w4=w4, n4=n4, accBase=accBase, addBase4=addBase, ancBase4=ancBase,
               addrBase4=addrBase, srcBase=srcBase, qResBase=qResBase, flagPos4=flagPos,
               trunc=trunc, numWin4=numWin4, tSize4=tSize4, tBase4=tBase4, cb=cb)
rowLoop1(w=w1, bits=reg, dlogBase=dlogBase, addBase=addBase, ancBase=ancBase,
         addrBase=addrBase, yBase=yBase, numWin=numWin1, tBase=tBase1, cb=cb)
for k in 0 ..< reg do
  measure(dlogBase+k) → c[cb]
  if c[cb]:
    X(dlogBase+k)
for j in 0 ..< numWin1 do
  for b in 0 ..< w1 do
    Rz(yBase+j·w1+b, -π/2^0)
```

Against `detailed_example_code.py::approx_modexp`: the loop over RNS primes, then the final
`loop1(i=len(periods))` uncompute, then `Q_dlog.del_by_equal_to(0)` (the measure-and-reset
sweep), then `qpu.z(loop1_vent[j, Q_k])` (the deferred phase correction, `Rz` at `k=0` = `Z`).

### Top-level parameters

| name | meaning |
|---|---|
| `P` | number of RNS primes (`len(periods)`) |
| `Pf[i]` | the i-th RNS prime — **array parameter** |
| `reg` | width of `Q_dlog`, the discrete-log accumulator |
| `w1`, `numWin1` | loop1 window width / count over the `y` register |
| `w3`, `numWin3`, `numExpWin3` | loop3 mul-window width, mul-window count, exponent-window count |
| `w4`, `numWin4`, `n4`, `trunc` | loop4 window width, count, accumulator width, truncation modulus |
| `nlow` | loop2 compression floor — how many low bits survive |
| `dlogBase, addBase, ancBase, addrBase, yBase, accBase, srcBase, qResBase, flagPos` | wire bases |
| `tBase1, tBase3, tBase4, tSize3, tSize4` | offsets/strides into the single flat table array `T` |
| `cb` | base index of the classical register |

`tBase*` exist because our gadgets read one array `T` while the paper uses three table
families (loop1's `Tfam`, loop3's `wTfwd`/`wTinv`, loop4's `Tf`); disjoint index ranges let
one array serve all three. That is bookkeeping, and the weld pins it — a wrong `tBase` moves
gate indices and the weld fails.

---

## 3. The per-prime body — the object that is welded

```
gadget perPrimeBody(w1, reg, dlogBase, addBase, ancBase, addrBase, yBase, numWin1, tBase1,
                    nlow, p, w3, bits3, numWin3, numExpWin3, eBase3, tSize3, tBase3,
                    w4, n4, accBase, addBase4, ancBase4, addrBase4, srcBase, qResBase,
                    flagPos4, trunc, numWin4, tSize4, tBase4, cb)
  rowLoop1(...)                 -- accumulate the windowed dlog sum into Q_dlog
  rowLoop2(...)                 -- compress Q_dlog mod (p-1)
  rowLoop3QuantumModPE(...)     -- in-place windowed modular exponentiation mod p
  copyResidueUp(...)            -- lift the residue into the loop4 register
  rowLoop4(...)                 -- truncated coset accumulation into Q_result
  copyResidueUp(...)            -- lift again (the paper's second copy)
  reverse:
    rowLoop3Rev(...)            -- unloop3 = Gate.reverse of the REVERSIBLE twin
  reverse:
    rowLoop2(...)               -- unloop2
```

This is 8 stages, matching `perPrimeBodyEGate`'s 8-fold `EGate.seq`. Two points worth
checking:

- **`eBase3 = dlogBase`.** loop3 reads its exponent from `Q_dlog` — the paper's
  `loop3(Q_dlog = Q_compressed)`. An earlier version passed a separate base and the weld
  failed at gate 63 (`CX 60 3` vs `CX 0 3`). The weld is what caught it.
- **`unloop3` reverses the *reversible twin*, not loop3.** `rowLoop3QuantumModPE` uses
  `measModNLookupAddStep` (2 table reads, measured); `rowLoop3Rev` uses
  `modNLookupAddStep` (4 reads, reversible). They are different circuits, and `unloop3Contig`
  is `Gate.reverse` of the latter. Compare the two gadget bodies in §4 — the read counts
  differ, which is exactly why the repo's own resource note says unloop3 costs double.

---

## 4. Every gadget reached (53), as printed by `Circ.prettyG`

Full listing: [dump_gidney25.txt](dump_gidney25.txt). Grouped here by role, with
what the parameters mean. Bodies are verbatim from the dump.

### 4.1 Leaves — the reversible primitives

```
gadget cuccaroMAJ(a, b, c)          -- MAJ a b c = CX c b ; CX c a ; CCX a b c
  CX(c, b)
  CX(c, a)
  CCX(a, b, c)

gadget cuccaroUMA(a, b, c)          -- UMA a b c = CCX a b c ; CX c a ; CX a b
  CCX(a, b, c)
  CX(c, a)
  CX(a, b)

gadget cuccaroMAJinv(a, b, c)       -- MAJ_inv a b c = CCX a b c ; CX c a ; CX c b
  CCX(a, b, c)
  CX(c, a)
  CX(c, b)

gadget cxCascade(n, cStride, cBase, tStride, tBase)
  for i in 0 ..< n do
    CX(cBase+cStride·i, tBase+tStride·i)
```

`a,b,c` are wire indices. `cStride`/`tStride` exist because the Cuccaro layout interleaves
accumulator and addend at stride 2 while contiguous registers use stride 1.

### 4.2 Adders

```
gadget cuccaroAdder(n, q)           -- n-bit Cuccaro: forward MAJ chain, reverse UMA chain
  cuccaroMajChain(n=n, q=q)
  cuccaroUmaChainRev(n=n, q=q)

gadget cuccaroMajChain(n, q)        -- MAJ on the triple at q+2k, ASCENDING
  for k in 0 ..< n do
    cuccaroMAJ(a=q+2·k, b=q+2·k+1, c=q+2·k+2)

gadget cuccaroUmaChainRev(n, q)     -- UMA at q+2(n-1-k), DESCENDING (repo recurses tail-first)
  for k in 0 ..< n do
    cuccaroUMA(a=q+2·(n-1-k), b=q+2·(n-1-k)+1, c=q+2·(n-1-k)+2)

gadget relocAdder(n, accBase, addBase)   -- Cuccaro on contiguous acc + contiguous addend
  relocMajChain(n=n, accBase=accBase, addBase=addBase)
  relocUmaChainRev(n=n, accBase=accBase, addBase=addBase)

gadget relocMajChain(n, accBase, addBase)
  for k in 0 ..< n do
    if k ≠ 0:  cuccaroMAJ(a=addBase+k-1, b=accBase+k, c=addBase+k)
    else:      cuccaroMAJ(a=addBase+n,   b=accBase,   c=addBase)

gadget relocUmaChainRev(n, accBase, addBase)
  for k in 0 ..< n do
    if n-1-k ≠ 0: cuccaroUMA(a=addBase+n-1-k-1, b=accBase+n-1-k, c=addBase+n-1-k)
    else:         cuccaroUMA(a=addBase+n,       b=accBase,       c=addBase)
```

`n` = bit width, `q` = base of the interleaved Cuccaro block, `accBase`/`addBase` = bases of
the contiguous accumulator / addend. The `DESCENDING` comments are load-bearing: the repo
recurses tail-first, and emitting ascending would break the weld (it did, once).

### 4.3 QROM / lookup

```
gadget unaryQROM(d, W, addrBase, ancBase, posBase, posStride, ctrl, base, tOff, cb)
  -- unary-iteration QROM read; 2^d - 1 Toffoli.  The TABLE is an array parameter.
  if d ≠ 0:
    CCX(ctrl, addrBase+d-1, ancBase+d-1)
    unaryQROM(d=d-1, …, ctrl=ancBase+d-1, base=base+2^(d-1), …)
    CX(ctrl, ancBase+d-1)
    unaryQROM(d=d-1, …, ctrl=ancBase+d-1, base=base, …)
    CX(ctrl, ancBase+d-1)
    measure(ancBase+d-1) → c[cb+d-1]
    if c[cb+d-1]:  X(ancBase+d-1)
  else:
    for j in 0 ..< W do
      if (T[tOff+base]/2^(W-1-j)) mod 2 ≠ 0:
        CX(ctrl, posBase+posStride·(W-1-j))
```

`d` = address width (recursion depth), `W` = output word width, `base` = the address prefix
accumulated so far, `tOff` = which table family. The leaf reads `T[tOff+base]` — so **the
table index is `tOff + base`, and `base` accumulates the address bits**: different windows
read different rows precisely because callers pass different `tOff`. The descending `W-1-j`
matches the repo's `cx_gates_from_indices`, which emits back to front.

```
gadget lookupReadAt(w, W, posBase, posStride, tOff)
  -- enumerate every address value; unary_lookup_multi_iteration runs them BACKWARDS
  for u in 0 ..< 2^(w) do
    unaryLookupIter(w=w, W=W, posBase=posBase, posStride=posStride, val=2^(w)-1-u, tOff=tOff)

gadget unaryLookupIter(w, W, posBase, posStride, val, tOff)
  addrFlipsX(w=w, val=val)
  prefixAndCascade(n=w)
  wordCnotsRev(W=W, posBase=posBase, posStride=posStride, ctrl=2·w, val=T[tOff+val])
  prefixAndUncompute(n=w)
  addrFlipsX(w=w, val=val)
```

This is GE2021's *other* QROM: X-flip enumeration rather than the AND tree. `val` is the
address being matched; `T[tOff+val]` its row.

### 4.4 loop1 — windowed dlog accumulation

```
gadget rowLoop1(w, bits, dlogBase, addBase, ancBase, addrBase, yBase, numWin, tBase, cb)
  for j in 0 ..< numWin do
    contigWindowAddStep(…, j=j, tOff=tBase+j·2^(w), …)

gadget contigWindowAddStep(w, bits, dlogBase, addBase, ancBase, addrBase, yBase, j, tOff, cb)
  copyWindowTo(w=w, yBase=yBase, j=j, addrBase=addrBase)
  unaryQROM(d=w, W=bits, addrBase=addrBase, ancBase=ancBase, posBase=addBase, posStride=1,
            ctrl=0, base=0, tOff=tOff, cb=cb)
  relocAdder(n=bits, accBase=dlogBase, addBase=addBase)
  mzDescending(W=bits, base=addBase, stride=1, cb=cb)
  copyWindowTo(w=w, yBase=yBase, j=j, addrBase=addrBase)
```

**`tOff = tBase + j·2^w`** — window `j` reads table rows `[tBase + j·2^w, tBase + (j+1)·2^w)`.
Each window genuinely reads its own table. (Contrast GE2021's `lookupAdd`, which hardcodes
`tOff = 0`; see the other document.)

`mzDescending` is `mzList` — measure-and-reset the addend back-to-front, releasing it.

### 4.5 loop2 — compression mod (p−1)

```
gadget rowLoop2(dlogBase, addBase, bits, nlow, p)      -- n from bits-1 DOWN to nlow
  for t in 0 ..< bits-nlow do
    contigCompressStep(…, n=bits-1-t)

gadget contigCompressStep(dlogBase, addBase, nlow, p, n)
  contigSubConst(…,     c=(p-1)·2^(n-nlow))
  contigGatedAddBack(…, c=(p-1)·2^(n-nlow))
```

★ **This is where `p` enters the circuit structurally**, via the constant `(p−1)·2^(n−nlow)`
loaded by `cPrepConst`/`cPrepMasked` as X / CX on the set bits. It is the *only* place a
change in `p` moves a gate — which is why the falsification test in §5 needed `nlow ≥ 2`.

### 4.6 loop3 — in-place windowed modexp mod p (measured), and its reversible twin

```
gadget rowLoop3QuantumModPE(w3, p, bits, numWin, numExpWin, eBase, tSize, tBase, cb)
  for k in 0 ..< numExpWin do
    measExpWindowModPInPlace(wE=w3, wM=w3, p=p, …, k=k, …)

gadget measModNLookupAddStep(w, bits, N, q, flagPos, tOff, cb)
  -- read ; add ; measure-clear ; mod-N reduce ; read ; compare ; measure-clear
  lookupReadAt(…)  cuccaroAdder(…)  mzDescending(…)
  modNReduceFlag(…)  lookupReadAt(…)  regCompareXor(…)  mzDescending(…)

gadget modNLookupAddStep(w, bits, N, q, flagPos, tOff)          -- the REVERSIBLE twin
  lookupReadAt(…)  cuccaroAdder(…)  lookupReadAt(…)
  modNReduceFlag(…)  lookupReadAt(…)  regCompareXor(…)  lookupReadAt(…)
```

Two reads vs four: the measured version replaces two lookups with measure-and-fixup. That
factor-of-two is the paper's measured-uncompute saving, and it is visible right here rather
than asserted.

### 4.7 loop4 — truncated coset accumulation

```
gadget rowLoop4(w4, n, accBase, addBase, ancBase, addrBase, residBase, flagPos, trunc,
                numWin4, tSize, tBase, cb)
  for j in 0 ..< numWin4 do
    contigLookupSubStep(…, j=j, tOff=tBase+j·tSize, …)

gadget contigLookupSubStep(…)
  contigWindowAddStep(w=w4, bits=n+1, dlogBase=accBase, …, yBase=residBase, j=j, tOff=tOff, …)
  contigReduceGate(accBase=accBase, addBase=addBase, flagPos=flagPos, n=n, trunc=trunc, cb=cb)

gadget contigReduceGate(accBase, addBase, flagPos, n, trunc, cb)
  CX(accBase+n, flagPos)                                  -- borrow bit → flag
  cPrepMasked(ctrlIdx=flagPos, addBase=addBase, c=trunc, n=n+1)
  relocAdder(n=n+1, accBase=accBase, addBase=addBase)      -- masked add-back of trunc
  cPrepMasked(ctrlIdx=flagPos, addBase=addBase, c=trunc, n=n+1)
  measure(flagPos) → c[cb]
  if c[cb]:  X(flagPos)
```

The complement table (subtraction as addition of `2^(n+1) − c`) is applied by the *caller*
through the `ArrEnv`, not inside this gadget — an earlier draft applied it in both places and
double-counted. The weld caught it.

---

## 5. What to attack

Honest list of where this program could still be wrong, ordered by how much it would matter.

### 5.1 The weld, and what it does and does not pin

[Gidney2025Composed.lean](Gidney2025Composed.lean) proves our `for i in 0 ..< P` loop equals
the repo's `ourModexpBranchEGate` — 2894 gates at `P=2`, compared instruction by instruction
after flattening. Split into an `rfl` theorem (the repo object is `noncomputable`, so it is
compared by the kernel, not evaluated) and a `#guard`.

Falsification checks, all of which **fail the build** as they should:

| perturbation | result |
|---|---|
| `Pf ≡ 7` instead of 5 | 2910 vs 2894 gates, first difference at gate 75 (`X 32` vs `X 33`) |
| our `P = 3` vs repo's 2 | 3900 vs 2600 gates |
| drop `i` from `tBase3` | the loop3 per-axis guard fails, and only that one |

### The fixture itself was hiding two of the three axes

An aggregate guard ("with all strides live the bodies differ") enforces only *at least one*
stride threading `i` — dropping the index from any single one leaves it passing. Worse, the
table `T = (5a+3) % 16` was **16-periodic**, while `tStr3 = 64` and the tail offset
`tBase1 + P·tStr1 = 16` are both multiples of 16. So loop3's `lookup3a[i,j,k]` and the final
`loop1(i=len(periods))` were threaded in the AST and changed **not one gate**.

Fixed: `T` is now `(5a + 3 + 9·(a/16)) % 16`, which is aperiodic in the strides, and the
aggregate guard is split into three per-axis guards (each zeroing the other two strides, at a
fixed prime) plus a tail guard. Verified by falsification: removing `i` from `tBase3` fails the
loop3 guard alone.

★ **The first check initially PASSED with the wrong prime.** At the original `bits=2, nlow=1`,
loop2's constant `(p−1)·2^(n−nlow)` masked to `n` bits exposes only bits `[0,nlow)` of `p−1` —
zero for *every* odd prime, so `p` never reached a gate. Parameters were changed to
`bits=4, nlow=2`. If you want to check one thing in this document, check that: a green weld
constrains only what the chosen parameters exercise.

### 5.2 The real gap: the repo's fold has a constant body

`ourModexpBranchEGate = seqAll ((List.range P).map (fun _ => perPrimeBodyEGate …))` —
note `fun _ =>`. Every prime runs a **byte-identical** circuit, so `p3` and all three table
families are fixed across iterations. The paper's loop varies them per prime (`loop3` takes
`p = periods[i]`; loop1/loop4 read `lookup1[i,j]`, `lookup3a[i,j,k]`, `lookup4[i,j]`).

**Correction (2026-07-25).** An earlier version of this section claimed our program "does vary
with `i`" on the strength of `p = Pf[i]`. That was half true and the half that was false is the
one that mattered: `perPrimeBodyCall` passed `tBase1`/`tBase3`/`tBase4` **with no `i` at all**,
so every RNS prime — and the final uncompute — read the *same* lookup rows. That is exactly the
`tOff=0` failure mode called out for GE2021 in [PROGRAM_GE2021.md](PROGRAM_GE2021.md) §D2, one
level up, in the program this document had signed off as sound. Credit to the reviewer who
found it; I had it in front of me in §4.4 and read past it.

Fixed. `perPrimeBodyCall` now passes `tBase* + i·tStr*`, and the final `loop1` uncompute uses
`tBase1 + P·tStr1` (the paper's `loop1(i=len(periods))`). Two environments make the remaining
gap a visible parameter choice rather than a missing index:

| environment | `tStr*` | `Pf` | what it is |
|---|---|---|---|
| `g2025Env` | positive | `Pf[i]` | the paper: prime `i` reads its own rows |
| `g2025EnvConstTables` + `arrsConstPrime` | 0 | constant | the repo object's `fun _ =>` |

Three build-failing guards keep this honest, including the sharp one that isolates the table
axis from the prime axis:

- at **fixed prime**, the paper's strides still make bodies `0` and `1` differ — so the table
  threading bites on its own, not as a side effect of `Pf[i]`;
- with **both** pinned, the bodies coincide — which is what `seqAll (… (fun _ => …))` means;
- the two whole-program instantiations differ.

So the weld still holds only at the degenerate setting, but that is now the repo object's
limitation alone. `RealModexpOverPrimesFold.lean:347` states the intended index-mapping form in
plan text; no such definition exists.

### 5.3 Smaller things

- **Weld parameters are tiny** (`w=1, bits=4, w3=1, w4=1, P=2`). Structure is pinned, but a
  bug that only appears at `w ≥ 3` would not show. The single-body weld at
  [GidneyWeld.lean](GidneyWeld.lean) does run larger cases per row (`rowLoop2` at `bits=12`,
  `unaryQROM` at `d=5`, `gidneyAddMeasured` at `n=32`).
- **`cb` (classical base) is reused across gadgets.** The lowering identifies a classical slot
  with the wire it was measured from, so a stale `cb` cannot silently read someone else's bit —
  but the *program* still passes `cb` around and nothing checks disjointness.
- **The tail is not welded.** `rowLoop1` uncompute, the `Q_dlog` clear and the `Z` sweep are
  in the top-level program but `ourModexpBranchEGate` covers only the per-prime fold, so the
  weld stops there.
- **`wellScoped` is a guard, not a proof.** It catches a typo'd variable reading as qubit 0
  (it caught one), but it is a `Bool` check at fixed parameters.

### 5.4 Where an escape hatch would hide, if there were one

This program contains no `prim` — no opaque named unitary that costs zero. `QFTinv`, `npar_H`,
`phaseup` and `cosetPrep` are all ordinary gadgets that expand to gates. If you want to verify
that claim rather than take it: `grep -n "prim" GidneyPrograms.lean` returns nothing, and the
`Circ` inductive above has exactly 14 constructors.

The one place a circuit can vanish silently is `toBaseCom!`'s `.getD Com.cskip`. This program
is `ctrlFree`, so `toBaseCom` cannot fail on it. The GE2021 program is not, and there it
did — see [PROGRAM_GE2021.md](PROGRAM_GE2021.md) §5.
