> ### ⚠ CORRECTION 3 — I claimed two gadgets needed building. Both already existed.
>
> I said closing the resource gap meant "building cheaper gadgets" without searching. Wrong on both:
>
> - **Phaseup**: `FormalRV/Arithmetic/Phaseup/PhaseupDef.lean` already provides it, and its
>   docstring says it IS "the √-cost construction Gidney-Ekerå charge" — select-swap, one-hot the
>   high half, CZ-walk the low half. Nothing to build. Its honest count is
>   `4(2^⌈w/2⌉−1)+2(2^⌊w/2⌋−1)` = 42 at w=6; the paper charges 8 = `2^(w/2)`, the asymptotic √ with
>   its own construction's constant factor dropped. The gap is the paper's, not the repo's.
> - **Adder**: the plain measured adder existed and was already welded. The bug was mine — the
>   paper's "1.5 additions" counts the subtract and the conditional add-back separately
>   (`detailed_example_code.py:239-240`), and I was charging a BUNDLED `gidneyModAddFixup`
>   (= `2(n+1)`, two additions' worth) for each counted addition. Fixed by using the plain adder.
>
> **AST cost is now 822,960,048/shot → 7.57e9 vs the paper's 6.5e9 — 1.16×** (was 1.29×). The
> residual is the phaseup constant factor plus `n` vs `n−1` per adder.

> ### ⚠ FURTHER CORRECTION — which gadgets are actually off
>
> I attributed the AST/paper gap to the lookup and the adder. Re-reading: `2^6−6−1 = 57`
> (main.tex:1204) is an explicit **"need AT LEAST"** bound in a TIMING argument, not a gate count;
> six lines later the paper quotes **"the 64 used by a 6 qubit lookup"**. Our lookup costs 63 and
> our adder 32 — both AGREE with the paper's own quoted figures.
>
> The two real discrepancies are the **phaseup** (ours 42 vs the paper's 8, 5.25x) and the
> **modular adder** (ours `2(r+1)` = 44 vs the paper's register-width 21, 2.1x). Closing either
> means building a cheaper gadget, not re-pricing this one.

> ## ⚠ CORRECTION (parametric-counter round) — the headline number is the COST MODEL, not the circuit
>
> The figures below (`6.5e9` for Gidney 2025, `2,622,824,448` for GE2021) price the paper's
> SCHEDULE with the paper's per-operation COSTS. They are not what these programs' gates add up to.
>
> `CostSym` — a recursive walk of the `Circ` AST returning the cost as an expression in the
> parameters — was applied to the actual programs (`Circ.pevalAt` inlines gadgets while leaving
> loops symbolic). Result for Gidney 2025:
>
> **AST-derived: 912,165,773 per shot → 8.39e9, against the paper's 6.5e9 — 1.29×.**
>
> Two structural leaf deltas account for it, and the repo already names both:
> - `unaryQROM` emits `2^w − 1` Toffoli (`T(d) = 1 + 2·T(d−1)`, proven by `tcount_unaryQROMAt`);
>   the paper charges Babbush's `2^w − w − 1` (main.tex:1204).
> - the Gidney adder emits `n`; the paper charges `n − 1` (main.tex:1196).
> - the phaseup gadget emits `4(2^⌈w/2⌉−1) + 2(2^⌊w/2⌋−1)`; the paper charges `⌊√(2^w)⌋`.
>
> I did **not** adjust the gadgets to close the gap — changing a welded gadget's gate count to hit
> a target is fudging a constant. The circuit costs what it costs, and both numbers are now
> build-failing guards in `Gidney2025Paper.lean` §6.
>
> GE2021 has the same shape and already stated it: AST `2,578,993,152` vs model `2,622,824,448`,
> gap `43,831,296` decomposed as `503808·1 + 503808·86`.
>
> So: **schedule and structure are the papers'; the gate counts exceed the papers' charges by a
> measured, explained amount.** Read every "matches the paper" claim below as about the model.

> # ✅ RESOLVED — this note has been rewritten; the retraction below is HISTORY
>
> The audit's central findings are all addressed. The decisive one it could not have known:
>
> **The paper's own generated cost table settles the loop3 address dispute, and the auditor was
> right.** `assets/gen/logical-cost-table.tex` gives per-`n` parameters and a Toffolis column.
> Reproducing it with the paper's own per-operation costs:
>
> | n | our total | paper | ratio |
> |---|---|---|---|
> | 1024 | 1.108e9 | 1.1e9 | 1.007 |
> | 1536 | 3.178e9 | 3.1e9 | 1.025 |
> | 2048 | 6.564e9 | 6.5e9 | 1.010 |
> | 3072 | 1.879e10 | 1.9e10 | 0.989 |
>
> — but **only with the MERGED `2·w₃` loop3-body address** (`detailed_example_code.py:193`). With
> the `w₃` that `tbl:subroutine-tallies` states, the same model gives 73–81% across all four rows.
> The paper's table is the outlier; my "correction" was backwards, as the auditor said. Four
> independent rows with independently varying `ℓ, w₄, f, m` — not a point-fit. A negative control
> guard keeps the `w₃` reading rejected.
>
> **GE2021 now matches the paper EXACTLY**: `503,808 × 5,206 = 2,622,824,448 =
> WindowedCostModel.toffoliCount 2048 3072 11`, using the paper's per-lookup cost
> `2n + n·g_pad/g_sep + 2^(g_exp+g_mul)`.
>
> Also fixed: the provenance claim (no longer cites a nonexistent object), the double-`open` cost
> collision, `classicalOK`'s missing `.call` arm, the BNF terminals plus the lossiness note, the
> gadget counts, the emitter script (dumps regenerate byte-identically), connectivity (a Gidney
> addend index `q + 3j` defined in the language, with a semantic run-the-circuit test and a
> negative control), the `ctrl = 0` silent no-op in BOTH programs, and the register overlap.
>
> Still open and stated in `AUDIT_RESPONSE.md`: these are `#guard` regression tests, not kernel
> `rfl` theorems (A9). See that file for the full point-by-point.
>
> ---
> *Historical retraction follows.*

> # ⚠ WITHDRAWN — the central provenance claim in this note is FALSE (see NOTE_GIDNEY2025.md for the shared findings)
>
> An adversarial review (111 findings) found this note's key claim unsupported. I verified the
> critical ones myself before accepting:
>
> 1. **`gidney2025RealModexp` DOES NOT EXIST.** There is no `def`, no `realModexpPerShotToffoli`,
>    and no theorem anywhere proving any object's `EGate.toffoli = 736656750`. *Every* occurrence
>    of that number in the repo is inside a comment. `RealModexpConnected.lean:266-269` records
>    that the composed object was **removed in the audit consolidation, and was value-FALSE**.
>    I read the file's 60-line header docstring — which quotes theorem statements in backticks —
>    and treated it as the artifact. `736656750` in these files is a hand-typed literal.
> 2. **The "two independent routes agreeing within a factor of 2" are one route.** Line 46 opens
>    `Gidney2025PaperCost` with an explicit name list that EXCLUDES `addCost`/`phaseupCost`;
>    line 49's unrestricted `open ToffoliReproduction` then supplies different functions of the
>    same names (`addCost r = 2(r+1)` vs `r`; select-swap phaseup vs `2^(a/2)`). Same eight-row
>    sum, two pricings. And `withinFactor 2` admits a 4× window — it passes by construction.
> 3. **The per-operation costs are not the paper's.** addition 68 vs the paper's 32
>    (main.tex:1196), phaseup 42 vs 8 (main.tex:1210), lookup 63 vs 57 (main.tex:1204). The
>    paper's own forms exist unused in the repo as `lookupCostPaper`/`phaseupCostPaper`.
> 4. **Not generated by `Circ.prettyG`.** `prettyG` renders only a top-level circuit — no gadget
>    bodies, no header. The dumps came from a scratch script I deleted, so "regenerable by the
>    same method" is false. The BNF also cannot parse its own dumps (`embed`, `forRangeDown`,
>    `forRangeH` terminals are wrong; `skip` has no production), and the gadget count is 33, not
>    the 26 claimed.
> 5. **`Circ.classicalOK` has no `.call` arm**, so its guard on a program that is three `call`s
>    is vacuous.
> 6. **Neither program is a connected circuit.** `gidneyAddMeasured` takes no base and bottoms out
>    at `CCX(0,1,2)`; every window's adder runs on the same wires and no lookup output reaches an
>    adder. The welds are taken at `qadd = 0`, exactly where that is invisible.
>
> What survives: the eight-row schedule and its iteration counts; the row-body welds as real
> gate-list equalities *at their chosen points*; `scIQFT` as a correct Griffiths–Niu ladder.
>
> The honest description is: **the paper's cost ledger transcribed into circuit-shaped syntax and
> priced with repo gadget costs** — not a program extracted from the paper, and not a match to the
> paper's resource count except through compensating deviations. Do not rely on this note until
> it is rewritten.

# Note for review — GE2021 (Gidney–Ekerå, arXiv:1905.09749)

**Artifact:** `FormalRV/Shor/Program/GE2021Paper.lean`, definition `ge2021FullShor`.
**Exact program text:** [PROGRAM_GE2021_EXACT.txt](PROGRAM_GE2021_EXACT.txt) — 173 lines,
regenerable via `scripts/emitters/EmitGidneyPrograms.lean`, covering the top level and all 27
reachable gadgets. Not a demonstration or an excerpt: it is the whole program.
**Build:** in the default target via `GidneyChain.lean`; `lake build FormalRV` = 9702 jobs green.

---

## 1. Syntax — BNF

Identical language to the Gidney-2025 note; the full BNF, the derived forms, and the reader's
notes (compile-time `ite`, truncated `sub`, `prim` as a refused escape hatch, why `inv` must be a
constructor, classical slots being wires) are in
[NOTE_GIDNEY2025.md §1](NOTE_GIDNEY2025.md#1-syntax--bnf). It is reproduced there in full rather
than duplicated here so the two notes cannot drift apart.

Neither program contains a `prim`.

The clause that matters most for *this* program:

```bnf
<circ> ::= … | "controlled by qubit" <gexpr> ":" <circ>   ; ctrl — QUANTUM control
```

`ge2021FullShor` contains **no `ctrl`**. That is the point: main.tex:590 says the controlled
multiplications "become $\ell_{exp}/g_{exp}$ **uncontrolled** multiplications" and :1015 says the
exponent qubits are used as **address** qubits. The previous GE2021 program quantum-controlled its
multiply, which is why `toGate?` refused it and its lowering was literally `Com.cskip`.

---

## 2. What the program is

A translation of `FormalRV.Shor.WindowedComposedAt.modExpAt`, the repo object the audit certifies
against the paper, plus the coset prep and the semi-classical read.

Top level (verbatim from the dump):

```
cosetPrepFromZero(bits=bits, cm=cm, N=N, Ninv=Ninv, k=kOff, regBase=regBase, accBase=accBase, addBase=addBase)
gModExp(w=w, W=W, bits=bits, qStart=qStart, numMults=numMults, numWin=numWin, tSize=tSize, cb=cb)
scIQFT(base=eBase, w=nExp, cb=eBase)
```

The four-level fold, each level a direct translation (verbatim from the dump):

```
gadget gModExp(w, W, bits, qStart, numMults, numWin, tSize, cb)
  -- modExpAt: seqAll over numMults multiplications
  for m in 0 ..< numMults do
    gMultiplication(w=w, W=W, bits=bits, qStart=qStart, m=m, numWin=numWin, tSize=tSize, cb=cb)

gadget gMultiplication(w, W, bits, qStart, m, numWin, tSize, cb)
  -- multiplicationAt: squaring pass (slice 2m) then multiply pass (slice 2m+1)
  gMultiplyAdd(w=w, W=W, bits=bits, qStart=qStart, m=2·m, numWin=numWin, tSize=tSize, cb=cb)
  gMultiplyAdd(w=w, W=W, bits=bits, qStart=qStart, m=2·m+1, numWin=numWin, tSize=tSize, cb=cb)

gadget gMultiplyAdd(w, W, bits, qStart, m, numWin, tSize, cb)
  -- multiplyAddAt: seqAll over numWin lookup-adds, table family (m,k)
  for k in 0 ..< numWin do
    gLaAt(w=w, W=W, bits=bits, qStart=qStart, k=k, tOff=(m·numWin+k)·tSize, cb=cb)

gadget gLaAt(w, W, bits, qStart, k, tOff, cb)
  -- laAt: babbushLookupAddAt at addrBaseOf/ancBaseOf for window k
  babbushLookupAdd(w=w, W=W, bits=bits, addrBase=qStart+2·bits+1+k·(2·w),
                   ancBase=qStart+2·bits+1+k·(2·w)+w, q=qStart, tOff=tOff, cb=cb)
```

`addrBase`/`ancBase` are the repo's own `addrBaseOf`/`ancBaseOf` written out in `GExpr`. The
single leaf `babbushLookupAdd` was already welded against `babbushLookupAddAt`.

---

## 3. Paper parameters and the count

main.tex:690 fixes `g_exp = g_mul = 5`, `g_sep = 1024`, `g_pad = 3 lg n + 10`. At `n = 2048`,
`n_e = 3072`, `lg n = 11`:

| quantity | value | source |
|---|---|---|
| `w = g_exp + g_mul` | 10 | main.tex:591 (lookup address width) |
| `numMults = numMultsOf 3072 5 5` | 246 | repo, checked in §4 |
| `numWin = numWinOf 2048 5 1024` | 1024 | repo, checked in §4 |
| lookup-additions `= numMults·2·numWin` | **503,808** | main.tex:697 |
| per lookup-add `= (2^10 − 1) + 2·2048` | **5,119** | Babbush read + Cuccaro adder |
| **total** `= 503808 · 5119` | **2,578,993,152** | matches the repo's proven `modExpAt` count |

The count is *derived* from the structure, not asserted.

### ⚠ Comparison to the paper's own reported figures (added after audit)

| reference | value | ours vs it |
|---|---|---|
| paper comparison table, n=2048 | 2.7e9 | −4.5% |
| paper's `WindowedCostModel` formula | 2,622,824,448 | −1.7% |
| paper's shipped `anc/estimate_costs.py` | 2.753e9 | −6.3% |

We are below all three, always in the favourable direction. The gap to the *formula* is the
repo's named `503808·1 + 503808·86` (below); the gap to the table and to `estimate_costs.py` is
NOT decomposed here and is an open item.

### ⚠ The factorization is not the paper's (added after audit)

Our fold is `246 × 2 × 1024`; the paper's is `614.4 × 2 × 410`
(`n_e/g_exp × 2 × n/g_mul·(g_sep+1)/g_sep`). The product agrees, through reciprocal 2.5× errors:
`numWinOf n g_mul g_sep := n / 2` **discards both window parameters**. Consequently our count is
constant across the paper's `g_sep` sweep while the paper's varies — so the agreement at
`g_sep = 1024` is a point-fit, not a match of the cost model.

### The gap to the paper's own formula, reproduced

`WindowedCostModel.toffoliCount 2048 3072 11 = 2,622,824,448`, against the circuit's
`2,578,993,152`. The difference is **43,831,296**, and it is a named formula, not slack:

```
503808 · 1   per-lookup rounding (2^w − 1 → 2^w)
503808 · 86  runway folding, n·g_pad/g_sep = 2048·43/1024 = 86
```

Both terms are checked separately, and `circuit + gap = model` is checked.

---

## 4. What is checked, and how to attack it

| check | location |
|---|---|
| all four composition levels welded **gate-for-gate** to the repo's levels | §2 of the Lean file |
| our cost model reproduces the per-lookup-add Toffoli cost | §3 |
| `numMults`/`numWin` agree with the repo's derivations | §4 |
| total = **2,578,993,152** | §4 |
| the model gap decomposes as `503808·1 + 503808·86` | §5 |
| well-scoped, `classicalOK` | §6 |
| semi-classical QFT contributes **0 Toffoli** | §6 |
| coset prep contributes **> 0** Toffoli | §6 |
| `full.toff = modexp + prep` | §6 |

**Falsification actually run:** dropping `tOff` from the lookup (the historical `tOff = 0`
defect, where every window reads the same table) fails all four level welds.

### Where to attack

1. **★ The prep is not free, and the headline excludes it.** `cosetPrepFromZero` multiplies in
   place by `N` through Cuccaro adders, so it carries real Toffolis — O(bits²) against the
   modexp's O(bits²·n_e). The paper's `ToffoliCount` formula counts only lookup-additions
   (main.tex:709 "the lookup additions make up essentially the entire cost"), so the prep sits
   *outside* the 2.58e9. An earlier version of this file asserted the whole wrapper was
   Toffoli-free; that was wrong and the guard caught it. Whether excluding the prep is
   legitimate is the paper's judgement, and is worth challenging.
2. **`numWinOf n g_mul g_sep = n / 2`** ignores both `g_mul` and `g_sep`. The repo comments that
   the runway factor `(g_sep+1)/g_sep` is carried by `numMultsOf` instead. Verify that.
3. **The total is a formula.** As with Gidney 2025, at RSA-2048 the program cannot be
   instantiated; §4 computes `lookupAddCount × perLookupAddToffoli`. Licensed by the level welds
   and the per-lookup cost check, but not the same as counting the object.
4. **Measurement-based uncomputation is charged as free.** main.tex:595 says unlookup costs
   `2·√(2^(g_mul+g_exp))`, "negligible compared to the lookup". `babbushLookupAdd` ends in
   `mzDescending` (measure-and-reset, 0 Toffoli), which encodes exactly that assumption.
5. **Recycling is absent.** The paper's ~20M-qubit figure comes from recycling the exponent
   qubits through a semi-classical QFT (main.tex:572, :608). `scIQFT` here is the plain
   Griffiths–Niu ladder on a full-width register — correct for the Toffoli count (it contributes
   none either way) but **not** the recycled circuit, so this program says nothing about the
   qubit count. The repo's per-window recycled object is
   `Audit/GidneyEkera2021/Recycled/Interleaved/RecycledEHInterleaved.interleavedPerWindowRecycledFF`;
   this program is not welded to it.
6. **Value correctness is not claimed here.** `modExpAt` *is* value-correct in the repo
   (`ModExpAtEncodedMatchesResidue`) — more than the Gidney-2025 object has — but the end-to-end
   factoring results live in the Audit capstones and are not transported to this program.

### Known-bad history worth knowing

The previous GE2021 program was per exponent **bit** with a quantum-controlled multiply, lowered
to `Com.cskip`, hardcoded `tOff = 0`, and gave its compute and uncompute passes byte-identical
arguments. It was welded to nothing and has been deleted.
