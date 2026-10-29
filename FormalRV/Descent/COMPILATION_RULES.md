# The parametric vanilla Shor program, and every rule that compiles it to PPM

Companion to [`PPMCompile.lean`](PPMCompile.lean). Two parts: **the program**, pretty-printed; and
**the rules**, in inference-rule form with the Lean lemma that discharges each one.

Every rule below is a *named, separately-checkable lemma with a local obligation* — the rule for
`seq` assumes its subprograms are already correctly compiled and establishes the composite; the
rule for `CX` mentions `CX` and nothing else. The final assembly (`soundAt`) is one rule
application per constructor.

---

## Part 1 — The program

### 1.1 The frozen top level

`shorProgram` in `FormalRV/Shor/Program/ShorFull.lean`, verbatim as a term, `m`/`bits`/`N`/`a`/`ainv` symbolic:

```
npar_H(m)
for j in 0 ..< m do
  controlled by qubit j:
    at offset m:
      modMulMCP(bits, N, a = a^(2^(m-1-j)) mod N, ainv = ainv^(2^(m-1-j)) mod N)
QFTinv(m)
measure_phase(m)
```

### 1.2 The gadget library, bottom-up

Each gadget is defined only in terms of the ones above it, bottoming out in `X` / `CX` / `CCX`.

```
MAJ(a,b,c)              CX(c,b) ; CX(c,a) ; CCX(a,b,c)
UMA(a,b,c)              CCX(a,b,c) ; CX(c,a) ; CX(a,b)
MAJinv(a,b,c)           CCX(a,b,c) ; CX(c,a) ; CX(c,b)

majChain(n,q)           for k in 0 ..< n do MAJ(q+2k, q+2k+1, q+2k+2)
majChainInv(n,q)        for k = n-1 down to 0 do MAJinv(q+2k, q+2k+1, q+2k+2)
umaChainRev(n,q)        for k = n-1 down to 0 do UMA(q+2k, q+2k+1, q+2k+2)
adder(n,q)              majChain(n,q) ; umaChainRev(n,q)

prepConst(bits,q,c)     for b in 0 ..< bits do  if bit b of c:  X(q+2b+2)
prepMasked(bits,q,c,f)  for b in 0 ..< bits do  if bit b of c:  CX(f, q+2b+2)

addConst(bits,q,c)      prepConst ; adder(bits,q) ; prepConst
condAdd(bits,q,c,f)     prepMasked ; adder(bits,q) ; prepMasked
condSub(bits,q,N,f)     condAdd(bits, q, 2^bits - N, f)
compareConst(bits,q,N,f)
                        prepConst(bits,q,2^bits-N) ; majChain(bits,q) ; CX(q+2·bits, f)
                        ; majChainInv(bits,q) ; prepConst(bits,q,2^bits-N)
ctrlCompare(bits,q,c,ctrl,f)
                        prepMasked(...,2^bits-c,ctrl) ; majChain ; CX(q+2·bits,f)
                        ; majChainInv ; prepMasked(...)

cAddModN(bits,q,N,c,ctrl,f)
                        unless c = 0:
                          condAdd ; compareConst ; condSub ; ctrlCompare ; CX(ctrl,f)

qubitSwap(a,b)          CX(a,b) ; CX(b,a) ; CX(a,b)
swapAccMult(bits)       for s in 0 ..< bits do qubitSwap(2+2s+1, 2+2·bits+1+s)
revRegSwap(n,oA,oB)     for r in 0 ..< n do qubitSwap(oA+r, oB+n-1-r)
encodeAdapter(bits)     revRegSwap(bits, 0, bits+2+2·bits+1)

modMulConst(bits,N,a)   for w in 0 ..< bits do
                          cAddModN(bits, 2, N, (a·2^w) mod N, 2+2·bits+1+w, 1)
modMulInPlace(bits,N,a,ainv)
                        modMulConst(bits,N,a) ; swapAccMult(bits)
                        ; modMulConst(bits,N,(N-ainv) mod N)
modMulMCP(bits,N,a,ainv)
                        encodeAdapter(bits) ; at offset bits: modMulInPlace ; encodeAdapter(bits)
```

### 1.3 Structural census of the expanded program

Measured (`Circ.expand shorGadgets 16 shorProgram`):

| | prim | ctrl | call | embed | leaf gates |
|---|---:|---:|---:|---:|---:|
| raw | 3 | 1 | 1 | 1 | 0 |
| expanded | 3 | 1 | **0** | 2 | **79** |

`noCall = true` (fuel 16 suffices) · `classicalFree = true` · `ctrlFree = false` · `basisDefined = false`.

All 79 leaves are `X` / `CX` / `CCX`. **The entire residual is 1 `ctrl` + 3 `prim`s.**

---

## Part 2 — The compilation rules

### Tier 0 — normalisation (`Circ → Circ`)

| pass | what it removes | Lean |
|---|---|---|
| `Circ.expand genv fuel` | `call` | `FormalRV/QParam/GateLang/CircAndGadgets.lean` (pre-existing) |
| `Circ.pushEmbed` | `embed` (offsets pushed to leaves) | removed from the tree (formerly `Descent/PushEmbed.lean`) |
| `Circ.elimCtrl` | `ctrl` (ancilla-mediated) | `Descent/CtrlElim.lean` |
| prim expansion | `prim` | `Descent/Prims.lean` |

`elimCtrl` rests on `ctrlAnc` / `applyNat_ctrlAnc` (`PPMCompile.lean` §5): `Gate.ctrlBy` returns
`none` on `CCX` because `Gate` has no 3-control gate, so control is realised with **one fresh
ancilla per Toffoli**, `ctrl c (CCX a b t) = CCX c a anc ; CCX anc b t ; CCX c a anc`. The ancilla
is uncomputed immediately, so **one ancilla per control-nesting depth** suffices — for `shorProgram`,
exactly one.

### Tier 1 — program → Clifford+T rotations (`Circ.rots?`)

Judgement `Γ ⊢ c ⇝⟨off⟩ rs`, read: *at qubit offset `off` under environment `Γ`, program `c`
compiles to rotation sequence `rs`.* `⟦e⟧` is `GExpr.eval`.

```
                                                        ───────────────────────── [C-Skip]   S_Skip
                                                        Γ ⊢ skip ⇝⟨off⟩ []

                                        ────────────────────────────────────────── [C-X]      S_X
                                        Γ ⊢ X q ⇝⟨off⟩ gateRots (X (off+⟦q⟧))

                                ────────────────────────────────────────────────── [C-CX]     S_CX
                                Γ ⊢ CX a b ⇝⟨off⟩ gateRots (CX (off+⟦a⟧) (off+⟦b⟧))

                        ────────────────────────────────────────────────────────── [C-CCX]    S_CCX
                        Γ ⊢ CCX a b c ⇝⟨off⟩ gateRots (CCX (off+⟦a⟧) (off+⟦b⟧) (off+⟦c⟧))

  Γ ⊢ a ⇝⟨off⟩ rs        Γ ⊢ b ⇝⟨off⟩ ss
 ─────────────────────────────────────────────────────────────────────────────── [C-Seq]      S_Seq
  Γ ⊢ a ⨾ b ⇝⟨off⟩ rs ++ ss

  Γ ⊢ b ⇝⟨off+⟦o⟧⟩ rs
 ─────────────────────────────────────────────────────────────────────────────── [C-Embed]    S_Embed
  Γ ⊢ embed o b ⇝⟨off⟩ rs

  Γ ⊢ a ⇝⟨off⟩ rs        Γ ⊢ b ⇝⟨off⟩ ss
 ─────────────────────────────────────────────────────────────────────────────── [C-Ite]      S_Ite
  Γ ⊢ ite p a b ⇝⟨off⟩ (if ⟦p⟧ then rs else ss)

  ∀k. Γ[v↦⟦lo⟧+k] ⊢ b ⇝⟨off⟩ body k
 ─────────────────────────────────────────────────────────────────────────────── [C-For]      S_ForRange
  Γ ⊢ for v in lo..<hi do b ⇝⟨off⟩ foldl (++) [] (body <$> range (⟦hi⟧-⟦lo⟧))
```

`[C-ForH]` (`S_ForRangeH`, head-first association, a `foldr`) and `[C-ForDown]`
(`S_ForRangeDown`, descending range) have the same obligation shape.

**Out-of-fragment rules.** `S_H` `S_Rz` `S_Measure` `S_Cif` `S_Prim` `S_Call` `S_Inv` each prove
`none = none` — the fragment boundary is a *theorem*, not a docstring remark.

**The one missing rule.** There is no `[C-Ctrl]`: `rots?` refuses `ctrl` while `toGate?` does not,
so the soundness statement is *false* there and no rule can be written. Tier 0's `elimCtrl`
discharges `ctrl` before Tier 1 ever sees it.

**Non-Clifford reduction happens in exactly one place** — `gateRots` (`FormalRV/PauliRotation/Compiler/GateBridge.lean`):

```
X q       ↦  [ (+π/2, X[q]) ]                                        Pauli
CX c t    ↦  [ (+π/4, Z[c]X[t]), (−π/4, Z[c]), (−π/4, X[t]) ]        Clifford
CCX a b t ↦  hGate t ++ cczGate(sort3 a b t) ++ hGate t              ← 7 × π/8 = T-count 7
seq g h   ↦  gateRots g ++ gateRots h
```

### Tier 2 — rotations → PPM (`lowerRot` / `lowerFlat`)

Threading an ancilla counter `a` and an outcome-slot counter `s`. `P` is the rotation's axis.

```
────────────────────────────────────────────────────────────────── [L-Pi]
 ⟨±π,  P⟩  ⇝⟨a,s⟩  []                                                     (global phase)

────────────────────────────────────────────────────────────────── [L-PiHalf]
 ⟨±π/2, P⟩ ⇝⟨a,s⟩  frame P                                                (Pauli frame)

────────────────────────────────────────────────────────────────── [L-PiQuarter]
 ⟨s·π/4, P⟩ ⇝⟨a,s⟩  c_s  = Meas P·Z[a]
                    c_s+1 = Meas X[a]
                    if c_s ^^ c_s+1 == 1 then P
                    (+ frame P  if negative)

────────────────────────────────────────────────────────────────── [L-PiEighth]
 ⟨s·π/8, P⟩ ⇝⟨a,s⟩  useT[a]
                    c_s   = Meas P·Z[a]
                    c_s+1 = MeasIf c_s then Y[a] else X[a]
                    if (neg ? c_s ^^ c_s+1 : c_s+1) == 1 then P

  r ⇝⟨a,s⟩ P₀        rs ⇝⟨a+rotAnc r, s+rotSlots r⟩ P₁
 ────────────────────────────────────────────────────────────────── [L-Cons]
  r::rs ⇝⟨a,s⟩ P₀ ++ P₁
```

Semantics of these five rules: `lowerFlat_denote` (`FormalRV/PauliRotation/Compiler/ToPPM/Induction.lean`) — matrix-exact on **every**
measurement branch. Composition of PPM programs: `progDenote_append'` (`FormalRV/PauliRotation/Compiler/ToPPM/Induction.lean`).
Threading algebra: `lowerFlat_append` (new, `PPMCompile.lean`).

`MeasIf` (`PPMStmt.measureSel`) is the *only* adaptive primitive, and exists solely because the π/8
block's two branches differ by a π/4 rotation, which no outcome-affine Pauli frame can express.

### Tier 3 — the QPE assembly (`qpeRots`, pre-existing)

```
qpeRots k oracle  =  hLayerRots k  ++  oracle  ++  aqft2Rots k
                     ‾‾‾‾‾‾‾‾‾‾‾‾      ‾‾‾‾‾‾      ‾‾‾‾‾‾‾‾‾‾‾
                     = prim npar_H     Tier 1      = prim QFTinv (BANDED, cutoff 2)
```

`QFTinv` is the one stage that is **not exact**. `R_k = R_z(2π/2^k)` is exactly Clifford+T only for
`k ≤ 3` (`= Z, S, T`); `k ≥ 4` is irrational-angle and provably not. The repo deliberately does not
axiomatise Solovay–Kitaev — it drops sub-cutoff rotations (Coppersmith) and *derives* the error.
See Part 3.

---

## Part 3 — Two honest answers

### 3.1 Is the emitted PPM program parametric?

**No.** The compiler is parametric; its output is not.

- `Circ.rots? env aenv off c` takes a **concrete** `VarEnv`/`ArrEnv` and evaluates every `GExpr` to
  a `Nat`. `lowerFlat` emits `List PPMStmt` with **literal** qubit indices and **literal** slot
  numbers.
- So the artifact is **one ground program per parameter tuple**. There is no `m` in it.
- The *theorem* is parametric — `soundAt` and `toPPM?_denote` are `∀ env aenv off` — so the
  compiler is uniformly correct at every instantiation. That is a real, but different, claim.

**Why this matters at scale.** T-count is `112·m·bits²`, and each `CCX` becomes 46 PPM statements.
At RSA-2048 parameters (`m = 4096`, `bits = 2048`) the flat program is ~10¹³ statements — not
representable, let alone checkable. The ground compilation is therefore a **demonstration at small
parameters**, not a scalable artifact.

Closing this is exactly the parametric PPM syntax (`PPMSym`: symbolic indices, first-class loops,
slots as relative back-offsets so well-formedness is checkable without unrolling). It is designed
but **not built**; `lowerFlat_append` is the threading lemma it needs, and that part is proved.

### 3.2 What does semantic correctness actually guarantee?

Four distinct claims. Two are proved, two are not — and they are routinely conflated.

| # | claim | status |
|---|---|---|
| **A** | the emitted PPM program realises the **banded** circuit's closed form, on every measurement branch, matrix-exactly | **PROVED** — `lowerShorQPE_denote` (`FormalRV/PauliRotation/Compiler/ToPPM/GadgetLowering.lean`), composing `lowerFlat_denote` + `shorQPE_rots_denote` |
| **B** | the per-rotation drop error is `‖R_z(θ) − I‖ = ‖e^{iθ}−1‖ ≤ |θ|`, and the dropped tail sums to `≤ 2π/2^c` | **PROVED, derived, no axiom** — `dropRotationError_le`, `aqft_ladder_error_budget` |
| **C** | therefore `‖compiled circuit − exact QFT circuit‖ ≤ 2π/2^c` | **NOT PROVED.** `ApproxQFT.lean` contains exactly five theorems, all about scalars and 2×2 matrices. The lift from per-rotation error to **circuit-level operator norm** (subadditivity over the composition) is absent. |
| **D** | the rotation-IR object `iqftMat n k` is the exact `IQFT_matrix` / `uc_eval (QFTinv …)` up to that error | **DOES NOT EXIST.** `QFTLadder.lean`'s own header calls this "the layer's known open item"; `FormalRV/PauliRotation/Correctness/ShorEndToEnd.lean` calls the bridge "unstarted". |

So the precise guarantee today is: **the PPM program is a provably faithful realisation of the
banded circuit, and the error model of the banding is derived rather than assumed — but the
circuit-level error bound (C) and the identification of the banded object with the exact QFT (D)
are not yet theorems.**

Consequently the chain does **not** currently reach the success-probability bound
`≥ κ/(log₂ N)⁴`. That would need (C), (D), and additionally the endianness bridge — `uc_eval` uses
`funbool_to_nat`, documented MSB-first (`FormalRV/Core/QuantumLib.lean`), while `applyMat` indexes by
`Nat.testBit`, LSB-first (`applyMat` in `FormalRV/PauliRotation/Semantics/BasisAction.lean`), so the two differ by a bit-reversal conjugation.

**(C) is the smallest and most valuable next theorem.** It is a genuine gap, not a limitation of
the approach: the ingredients are proved and what is missing is the composition step.
