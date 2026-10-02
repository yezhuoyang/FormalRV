# The Cain–Xu LP code blocks — notes, numerical verification, and the gaps

Source: `Library/2603.28627/source/main.tex`, Appendix A (`app:codes`), lines 291–400.
Verifier: `scripts/validation/legacy/validate_cainxu_lp_codes.py` (exact GF(2), no sampling).

## 1. The construction

`LP(A, A†)` with `A ∈ R^{r_A×n_A}`, `R = 𝔽₂[x]/(x^ℓ+1)`, and the second factor always the
**conjugate** transpose `A†` (`p(x) ↦ p(x⁻¹)`), not the plain transpose. Over the ring,

```
Hx = [ A ⊗ I_{n_A} | I_{r_A} ⊗ A† ]        Hz = [ I_{n_A} ⊗ A | A† ⊗ I_{r_A} ]
```

then each ring entry lifts to its `ℓ×ℓ` GF(2) circulant. The conjugate is what makes the CSS
condition cancel: `transpose(lift A†) = lift A`, so `Hx·Hzᵀ = A⊗A† + A⊗A† = 0`. Using the plain
transpose breaks it — the repo records this with a tiny oracle (`Algebraic.lpTiny`).

```
n = (r_A² + n_A²)·ℓ      k ≥ (n_A − r_A)²·ℓ      weight = r_A + n_A      d ≤ min((r_A+1)!, (n_A+1)!)
```

## 2. The three memory blocks (and the processor block)

| | seed | ℓ | n | k | k lower | excess | d | wt | rate |
|---|---|---|---|---|---|---|---|---|---|
| `lp³ᐟ⁵₂₀` **processor** | 3×5 | 33 | 1122 | **148** | 132 | +16 | ≤20 | 8 | 0.132 |
| `lp³ᐟ⁷₁₆` memory small | 3×7 | 45 | 2610 | **744** | 720 | +24 | ≤16 | 10 | 0.285 |
| `lp³ᐟ⁷₂₀` memory medium | 3×7 | 75 | 4350 | **1224** | 1200 | +24 | ≤20 | 10 | 0.281 |
| `lp³ᐟ⁷₂₄` memory large | 3×7 | 91 | 5278 | **1480** | 1456 | +24 | ≤24 | 10 | 0.280 |

Architecture (Fig. 1b): the **memory** block stores logical qubits; they are teleported to the
**processor** block, where sequential PPMs execute the computation, then teleported back. So the
memory code sets *capacity* and the block error rate; the processor code sets *surgery cost*. All
PPMs are of the form `Z̄ᵢP̄` or `X̄ⱼ`, with `P̄` arbitrary on the processor — which is why ancilla
cost scales with the processor size, not the memory block.

## 3. What the numerics establish

Every entry of every seed matches `FormalRV/QEC/Instances.lean` entry for entry (checked, §0 of the
script — a second transcription of the paper, compared against the repo's).

For all four codes, exactly and over GF(2):

- `n = (r_A²+n_A²)·ℓ` ✔
- `Hx`, `Hz` are `(r_A·n_A·ℓ) × n` ✔
- every stabilizer row has weight exactly `r_A + n_A` ✔
- **`Hx·Hzᵀ = 0`** ✔ — 495²/945²/1575²/1911² pairs
- **`k = n − rank Hx − rank Hz` = 148 / 744 / 1224 / 1480** ✔ — matching the paper in all four cases,
  with rank deficiency 8/8 (proc) and 12/12 (all three memory codes)

⚠ Before this, **no LP code in the repo had either its CSS condition checked or its `k` derived.**
`Instances.lean`'s header admits the first ("infeasible to elaborate here"); the `k` values were the
paper's. The only checked number, `n`, follows from the construction by arithmetic and could not
have been wrong.

## 4. Vanilla Shor on these blocks

Compilable instance: **21 logical qubits** (`shor_logical_qubits`, `rfl`), **25,097 seams**.

| block | k | blocks | N/block | physical | phys/logical | utilisation |
|---|---|---|---|---|---|---|
| processor | 148 | 1 | 1609 | 1,609 | 76.6 | 14.2% |
| memory small | 744 | 1 | 3543 | 3,543 | 168.7 | 2.8% |
| memory medium | 1224 | 1 | 5913 | 5,913 | 281.6 | 1.7% |
| memory large | 1480 | 1 | 7177 | 7,177 | 341.8 | 1.4% |

Footprint convention is the paper's own: `N = n + ⌊(n−k)/2⌋` (data plus one basis of stabilizer
ancillas, X and Z measured sequentially).

## 5. The gaps

**G1 — the distance is unverified, everywhere.** Every `d` is an *upper bound* from a randomized
BP-OSD decoder search over ≥25,000 trials (main.tex:307). It is not a proof, nothing in this repo
reproduces it, and rank arithmetic cannot confirm it. This is the largest gap between "the code
exists with these `n`, `k`" (now checked) and "the code corrects this many errors" (unchecked).

**G2 — the VM cannot tell the processor block from the medium memory block.** Both are `d=20`,
`τ_s=14`, and the provenance header carries only `d`, `react`, `factories` plus the hold table. The
shipped Shor listing is therefore **accepted unchanged on `cainxu-lp-mem-d20`** as well as on
`cainxu-lp-d20`, even though one block is 1122 qubits and the other 4350. The header carries no `n`
and no `k`, so the check that exists cannot fire on the difference. (It *does* fire on d=16 and
d=24 — `ScheduleMismatch`, correctly.)

**G3 — instance/capacity mismatch is the dominant cost.** 21 logical qubits in a block built for
1480 is 1.4% utilisation: 342 physical per logical against 4.8 at the design point, a **70×
overhead attributable entirely to instance size**, not to the code or the compiler. Scaling the
*code* is now done; scaling the *instance* is not, and no figure from §4 should be quoted as a
resource estimate.

**G4 — time is unaffected by the choice of block.** 25,097 seams × τ_s × 1 ms = 276 s / 351 s /
402 s at τ_s = 11/14/16. The seam count is a property of the circuit, so a larger code buys capacity
and never speed.

**G5 — `CodeKDerived.lean` does not exist.** `L4_Code.lean:84` says the expensive rank computation
was "MOVED to `FormalRV.Audit.CainXu2026.CodeKDerived`". There is no such file. The `k` values it
was supposed to derive are the ones §3 now derives numerically.

**G6 — the numerical result is Python-only, and cannot currently be Lean-side.** Rank at `n = 5278`
is far outside `decide`, and `native_decide` is banned by the standing constraints. So §3 is a
cross-language seam of exactly the kind `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` C2 records elsewhere: two
implementations, agreement measured rather than proved. Closing it needs a structural proof of the
rank (a homological argument over the ring), not a bigger computation.

**G7 — no semantic bridge, for any of these codes.** There is still no encoding map from Shor's
logical qubits to `(block, index)`, and no theorem that the PPM denotation is preserved under
encoding. §4 is capacity and cost arithmetic; it is not a claim that Shor *runs* on these blocks.
