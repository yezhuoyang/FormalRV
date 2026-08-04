# Gap report — Cain–Xu 2026 App. F (time-efficient RSA-2048), against a built circuit

**Scope.** Logical circuit only. Every "our count" below is measured off an instantiated AST or a
closed form `#guard`-validated against one. QEC, code, surgery and hardware overheads are held
**exactly as the paper specifies** — the impact column changes only what the logical circuit costs.

**Sources.** Paper: `Library/2603.28627/source/main.tex`. Adder: Draper–Kutin–Rains–Svore,
`Library/quant-ph.0406142/source/log-adder.tex` (fetch: `scripts/fetch_qcla_source.py`).
Our circuits: `FormalRV/Shor/Program/{QCLA,GE2021QCLA,Layering}.lean`.
Our measurements: `FormalRV/Audit/CainXu2026/QCLARecompilation.lean`, `scripts/QCLASymbolicCostRSA.lean`.

---

## 0. What the paper claims, and how 97 days is actually obtained

> "For the RSA-2048 factoring problem … parallelized architectures with ≈ 102,000 qubits can
> potentially achieve runtimes of 97 days." — **main.tex:164**

> "As a proxy for the time reduction relative to these serial architectures, we consider replacing
> linear-depth ripple-carry addition … with logarithmic-depth quantum carry-lookahead addition …
> we expect that the speedup between the ripple-carry and carry-lookahead adder is a reasonable
> proxy for the speedup of the full circuit." — **main.tex:751**

> "Our goal is not to specify concrete circuits or instruction sets." — **main.tex:755**

**The 97 days is not a depth calculation.** Reconstructing App. F's own model — `P = 1160` CCZ
states per distillation, `8 × 15 n_batch = 240 τ_s` per distillation (main.tex:762), `n_batch = 2`
(main.tex:780), `3τ_s = 2d` with `d = 20` (main.tex:762), 1 ms cycle (main.tex:164) — gives a
factory throughput of **362.5 CCZ/s**. At GE2021's ripple-circuit Toffoli count that is

```
2.733e9 / 362.5  =  87 days        vs the paper's 97 days
```

Dividing the balanced-architecture runtime (~10⁴ days) by their stated adder speedup (~427×) gives
**23 days**, which is not 97. So the headline is **magic-state-throughput-limited at the ripple
count**, and the adder-speedup proxy is not what actually sets it.

⚠ That is itself an internal tension worth flagging: the paper motivates the time-efficient point
with an adder *depth* argument (main.tex:228, 751) but its number follows from *state throughput*.
Which of the two is intended changes which gaps below dominate; the impacts are given for both.

---

## G1 — The Toffoli count of the circuit being priced is 4.16× the one carried forward

| | |
|---|---|
| **Paper says** | "the total number of logical qubits which need to be stored, given by the sum of the number of logical qubits **from the original compilation** [gidney2019how] and the number of ancilla logical qubits required for carry-lookahead addition" — **main.tex:774**. App. F substitutes a *depth* and inherits GE2021's resource baseline. It never re-derives a Toffoli count for the QCLA circuit. |
| **Our count** | Per lookup-addition at full RSA-2048 width (`w=10, bits=2048, c_sep=1024, pieceLen=1060`), by symbolic AST walk: **ripple 5,315 → QCLA 22,115**. × 514,140 lookup-additions (fold arity `#guard`ed): **2.733×10⁹ → 1.137×10¹⁰**. |
| **Factor** | **×4.16** (×4.33 against GE2021's own published 2.62×10⁹ model figure) |
| **Why** | Draper's in-place QCLA is `≈10n` Toffolis against Cuccaro's `≈2n`. Confirmed exactly against Draper §5.1/§6.1. |
| **Pre-empting "you priced the wrong variant"** | App. F's ancilla line matches Draper's *out-of-place* row, so one may argue we should have used the `5n` adder. But GE2021 accumulates **in place** 514,140 times, and serving an in-place accumulator with an out-of-place adder needs compute–copy–uncompute = **two** out-of-place adders. On Draper's own numbers `2 × 5,260 = 10,520 > 10,504` — out-of-place is *dearer*, plus an extra `n+1`-wire register. The `5n` figure is unavailable to this kernel. `#guard`ed at 5 widths. |

**Impact.** Since the runtime is throughput-limited (§0), it scales directly with the count:

```
factory-limited time at the QCLA count = 1.137e10 / 362.5 = 363 days      (vs 87 days at ripple)
```

**→ 97 days becomes ≈ 363 days from this gap alone, holding P, the factory, the code and the
hardware fixed.** Equivalently: to keep 97 days the factory must be **4.16× larger**, which the
102,000-qubit budget does not carry.

---

## G2 — The ancilla line omits a whole register, under either reading

| | |
|---|---|
| **Paper says** | "the number of ancilla logical qubits required for carry-lookahead addition, **`n − 2log(n)`**, where `n` is **the number of bits in the adder**" — **main.tex:774**. And "≈ 4 log(n) parallel layers" — **main.tex:760**. |
| **⚠ Correction** | An earlier version of this report read `n` as the key size. **That was wrong** — main.tex:774 says "the number of bits in the adder". Read as written, at the runway-piece width: `1060 − 20 = 1040` per adder, which matches our measured propagate tree (1,047) to **0.7%**. The "key size vs piece width" framing is withdrawn. |
| **The real gap** | The line covers the **propagate tree only**. Draper §5.1 (out-of-place) counts `n − w(n) − ⌊log n⌋` ancillae *because the carries live in the `n+1`-bit **output** register*; §5.2/§6.1 (in-place) counts `2n − w(n) − ⌊log n⌋ − 1` *because the carries are then **ancilla***. **Either way an `n`-bit adder needs `n+1` wires beyond the tree** — as output register or as carry register — and App. F budgets neither. |
| **Our count** | Per runway piece: tree 1,047 + register 1,061 = **2,108**; two pieces = **4,216**, against 2,080 budgeted. |
| **Factor** | **×2.02**, and it does not depend on which variant is meant. |

**Impact.** Processor logical = GE2021's ~6,190 + adder ancilla, ÷ `r = 0.3` (main.tex:774):

```
paper :  (6190 + 2080) / 0.3  =  27,600 processor physical
ours  :  (6190 + 4216) / 0.3  =  34,700                        →  +7,100
```

**→ ≈ 102,000 becomes ≈ 109,000 qubits, +7%.** This is an error *inside the paper's own model*,
independent of anything we built, and it survives the correction that prompted it.

## G3 — The lookup does not share the adder's parallelism: its max layer width is **1**

| | |
|---|---|
| **Paper says** | "Similar linear-to-logarithmic-depth reductions are **also possible** in lookup tables [zhu2024unified], which together with adders comprise the dominant Toffoli counts" — **main.tex:751**. Assumed, not constructed, and citing a *different* lookup construction from the one GE2021 uses. |
| **Our count** | GE2021's `unaryQROMSegCoh`, measured at every address width `w = 3 … 10` including the RSA width: **`2^w − 1` Toffolis, depth = `2^w − 1`, max layer width = 1**. At `w = 10`: 1,023 Toffolis in 1,023 layers. It is a strictly serial AND-chain. |
| **Factor** | `P` multiplies width; the width is **one**. At `P = 1160` the lookup runs at **1/1160 utilisation**. |

**Impact.** The lookup's depth is a floor no adder improvement and no value of `P` can cross:

```
514,140 kernels × 1,023 layers × 3τ_s  =  244 days
```

**→ ≈ 244 days for the circuit as inherited, even with a free adder and an infinite factory.**

⚠ **This is a floor for the inherited circuit, not for lookups in general** — the earlier "hard
floor" wording was too strong. A one-hot decode tree computes the same `2^w − 1` AND terms in depth
`w` rather than `2^w − 1`. Granting that entirely (§ Charitable bound) moves the runtime from 582 to
284 days: it **does not close the gap**, because the Toffoli COUNT is unchanged (a tree reorganises
the ANDs, it does not remove them) and the runtime is throughput-limited. It also costs `2^w = 1024`
ancillas per lookup, unbudgeted, and reaches width 512 < `P` = 1160.

⚠ A select-swap/QROAM lookup *does* buy depth — but it is a different circuit with a different
Toffoli count, ancilla budget and optimal window parameters `(c_exp, c_mul)`, i.e. exactly the
global recompilation main.tex:755 declines. The claim is not "no parallel lookup exists"; it is
that the one in the priced circuit has width 1, and swapping it invalidates the counts inherited
alongside it.

---

## G4 — Applying the adder's speedup to the whole circuit over-credits by ~16×

| | |
|---|---|
| **Paper says** | "We compute the factor speedup compared to the balanced architecture by comparing to the time cost of the ripple-carry adder, given by `(2d/3)·25n` and `(2d/3)·2·15n` … We take the ratio of these time estimates with the depth of the carry-lookahead adder, and take the average" — **main.tex:780**. That ratio is then used as the whole-circuit factor (main.tex:751). |
| **Our count** | Within the time-efficient architecture, per lookup-addition: **adder 2,120 → 44 layers = 48×**, but the **kernel 3,143 → 1,067 layers = 2.94×**, because the lookup's 1,023 layers are untouched. Depth law `kernel = lookup + adder` `#guard`ed at 5 points. |
| **Factor** | **48 / 2.94 = 16.3× over-credit** at the circuit level. Ceiling with a *free* adder: 3,143/1,023 = **3.07×**. |

**Impact (if the runtime were depth-limited rather than throughput-limited).** Replacing the
adder-derived factor by the measured circuit-level factor multiplies the runtime by ~16.

**This is an algorithm-level statement, not a per-kernel one.** The modexp's depth is *linear* in
the kernel count with constant marginal cost (measured, both circuits), so the modexp is 514,140
copies of the same shape with no amortisation — the per-kernel ceiling is the whole circuit's.

---

## G5 — The controlled adder's `4 log n` is CONFIRMED, but costs `+2n` unbudgeted ancilla

| | |
|---|---|
| **Paper says** | "In both cases, the circuits are comprised of ≈ 4 log(n) parallel layers of Toffoli gates" — **main.tex:760**, i.e. for controlled *and* uncontrolled. Draper constructs **no** controlled adder. |
| **Our count** | Built explicitly (`qclaCtrlInPlace`: CNOT fan-out → mask the augend into a fresh register with `n` disjoint Toffolis → uncontrolled adder → unmask → un-fan-out), exhaustively validated on **both** control branches. At `n = 1060`: depth **46 = 4·10+6**, max width **1,060** (unchanged), Toffolis 12,640 (+2n, +20%), ancilla **4,228 (+2n, ×2.0)**. |
| **Verdict** | **The depth claim is right**, on a circuit that now exists. The cost is ancilla, not depth: `+2n` for a masked copy and an `n`-wire cat register, plus a Clifford fan-out tree that "we neglect Cliffords" (main.tex:760) hides — and the width depends on it entirely. |
| **Factor** | Two runway pieces: 8,456 vs the single 2,026 line = **×4.17**. |

**Impact.** GE2021's runway additions are *uncontrolled*, so this does not move G1/G2's numbers for
this compilation. It settles the paper's separate claim about controlled adders, which it says "can
each appear in cryptographic algorithms, depending on the particular circuit" (main.tex:760). Where
they do appear, the ancilla line is short by ~4×, i.e. **+21% qubits** rather than +7%.

**Attributable negative control:** the same `n` masking Toffolis, same gate count, with `n`
fanned-out control copies → depth 1 / width `n`; with one shared control → depth `n` / width 1.

---

## G6 — `Σ⌈w_ℓ/P⌉` exceeds the layer count, as the paper's own batching rule implies

| | |
|---|---|
| **Paper says** | "At each step, the maximum possible number of Toffolis are implemented, corresponding to either `P` … or the number of remaining Toffoli gates in the current Toffoli layer, whichever quantity is smaller" — **main.tex:762**. That is `Σ_ℓ ⌈w_ℓ/P⌉`. But the time is then quoted as `≈4 log(n)` **layers** (main.tex:760). |
| **Our count** | Real width histogram of the two-piece RSA-2048 addition: **44 layers, 49 batches at `P = 1160`** (231 at `P = 100`). |
| **Factor** | **+11%** on the adder stage; ~+0.5% on the kernel. |

**Impact.** Negligible at `P = 1160`, material at smaller `P`. Listed for completeness — it is a
real inconsistency between two sentences of App. F, not a material error.

---

## What we CONFIRMED (not gaps)

- **The uncontrolled adder's `4 log n` depth is right.** Measured `4⌊log₂ n⌋ + 4` up to `n = 1060`;
  matches Draper's published depth minus his 6 Clifford time-slices, exactly.
- **The `≈1n` ripple baseline is right** for this circuit, by coincidence of structure: GE2021 adds
  in 2 runway pieces of width 1060 *in parallel*, giving `2 × 1060 = 2120 ≈ n` layers.
- **The controlled adder's `4 log n` is achievable** (G5).

---

## Charitable bound — every objection granted at once

Each gap above can be met with "those are not the parameters or sub-circuits we would have used."
Four such replies are reasonable: out-of-place adder (R1), one-hot tree lookup (R5), re-optimised
windows (R6), no runways (R7). `FormalRV/Audit/CainXu2026/QCLACharitableBound.lean` grants them —
all four, simultaneously, with `(g_exp, g_mul)` re-optimised over `[3,9]²` for each configuration,
and using **Draper's own published counts rather than our circuit's** so that our 0.3% construction
overhead cannot be blamed.

| configuration | runtime | Toffolis |
|---|---|---|
| **paper claim** | **97 days** | 2.73×10⁹ (inherited) |
| ours as measured, every objection denied | 582 days | 1.38×10¹⁰ |
| + R5: one-hot decode tree lookup | 284 days | 8.96×10⁹ |
| + R7: no runways, one 2048-bit adder | 273 days | 8.60×10⁹ |
| + R1: out-of-place adder at `2 log n` | **159 days** | **5.05×10⁹** |

**With every objection granted the runtime is still 1.64× the claim and the Toffoli count 1.84× the
one carried forward.** The gap is not an artefact of our construction choices.

Two checks on the re-optimiser: it independently reproduces **GE2021's own window choice** for the
ripple circuit (validating the cost model rather than assuming it); and it reports **both** optima,
since minimising magic-state demand pushes the window up (to `(6,7)`, count ratio 3.28×) while
minimising runtime pushes it down (to `(4,5)`) — reporting only one would let us pick the flattering
one.

## What we confirmed, stated first

Before the gaps: **the three quantitative claims App. F makes about adders are all correct.**

- the uncontrolled QCLA is `4 log n + 4` layers (measured to `n` = 1060, matching Draper's published
  depth minus his six Clifford slices);
- the `≈1n` ripple baseline is right for this circuit;
- the controlled adder achieves `4 log n` — on a circuit we had to build, since Draper provides none.

The gaps are not in the adder model. They are in what surrounds it.

## Bottom line, all QEC/hardware held fixed

| quantity | paper | ours | factor |
|---|---|---|---|
| RSA-2048 modexp Toffolis | 2.73×10⁹ (ripple, inherited) | **1.137×10¹⁰** | ×4.16 |
| adder ancilla, logical | 2,080 | **4,216** (8,456 if controlled) | ×2.02 (×4.07) |
| physical qubits | ≈102,000 | **≈109,000** (≈123,000 if controlled) | +7% (+21%) |
| runtime, throughput-limited | 97 days (87 reproduced) | **≈363 days** | ×4.2 |
| runtime, incl. lookup depth floor | — | **≈590 days** | **×6.1** |
| runtime floor, free adder + infinite factory | — | **≈244 days** | ×2.5 |

**Under maximum charity the numbers are 159 days and 5.05×10⁹ Toffolis — still 1.64× and 1.84×.**

**The single most consequential finding is G1 + G3 together:** the runtime is set by magic-state
throughput at a Toffoli count 4.16× too low, and even removing that, the serial lookup floors it at
2.5× the claim. **≈ 97 days → ≈ 1.6 years**, a factor of ~6, on the paper's own architecture.

The most *robust* finding is **G2**, because it needs nothing we built: it is App. F against its own
cited source, and holds under either reading of which Draper variant is meant.

⚠ **Confidence.** The circuit-level counts (Toffolis, depths, widths, ancilla) are measured and
regression-guarded. The runtime propagations reconstruct App. F's model from its stated constants;
that reconstruction yields 87 days where the paper states 97, so treat the runtime column as
accurate to ~15%, and the *factors* as more reliable than the absolute days.
