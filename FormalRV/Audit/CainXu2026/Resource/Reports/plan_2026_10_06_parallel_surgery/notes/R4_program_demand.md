# R4. Where the CainXu2026 program needs same-block parallel PPMs, and what they are worth

Date: 2026-10-06. Read-only task; nothing was compiled, no VM or lake run. Small Python only
(`R4_program_demand_model.py` in this folder: integer arithmetic, a few MB).

Status words: **READ** = read from an installed file; **COUNTED** = computed by the script from the `.qec`
index formulas at the paper point; **MODEL** = arithmetic on those counts and on unit costs, not a compile.

Sources:
- `.qec`: `FormalRV/Audit/CainXu2026/CainXu2026.qec`, read through `scripts/program_sources.py read_program`
  (joined text 10,017 lines, md5 `cd44247853e4b7307b8ddd1d872d1615`, the stage installed 2026-10-04). Line
  numbers below are lines of that joined text. It has `grid-layers` but **not** `fuse-fanout`; the M3 run
  compiled a different, uninstalled `.qec` (md5 `03a38ec7…`, `Milestones/M3_fanout_fan_s3_minarms/qec.md5`),
  which I did not read. The gadget bodies other than the fused fan-out are assumed equal.
- Paper point: `Resource/System/Full/CainXu2026.paper_point.inputs` (bits = pieceLen = 2086, lgPiece = 11,
  W = 2048, wExp = wMul = 5, pBase = 0, wBase = 4173, ancZone = 8346, addrZone = 12519, numMults = 606,
  numWinMul = 418). Lookup-additions: 606 × 2 × 418 = 506,616.
- Times: `Resource/System/Full/runtime_breakdown_at_paper_point.txt` (installed, 64.13 M d) and
  `Resource/System/Milestones/M3_fanout_fan_s3_minarms/runtime_breakdown_at_paper_point.UNACCEPTED.txt`
  (7,783,794 d; checked by the compiler's C6 spans, 4,753 C6 trip items unverified, not VM-replayed, not accepted).
- Paper: `Library/2603.28627/source/main.tex`, lines quoted in `R1_paper_claims.md`; I re-read :753, :760, :763,
  :764, :766, :768, :770, :776, :778, :780.

## 0. Findings in short

1. **The adder is the only gadget whose demand is "many logically disjoint PPMs at once".** One 2,086-bit
   carry-lookahead addition is 84 Toffoli layers (20,758 Toffolis) and 4 CX layers (8,339 CX). Every layer acts
   on pairwise distinct logical qubits (COUNTED). The widest layer has 2,085 Toffolis; two layers exceed
   P = 1,160, so the paper's batching rule (`main.tex:770`) gives 86 batches, which is the "86 layers" of the
   10-05 notes.
2. **The demand is same-block and mixed-type.** At the paper point a single LP24 block carries up to 1,480
   factors of one layer, i.e. every logical qubit of the block is in a PPM at the same time. In 78 of the 84
   Toffoli layers some block carries Z-type and X-type factors together (Toffoli controls are measured in Z,
   the target in X). Only 2,834 of 20,758 Toffolis have all three operands in one block; the rest are spread
   over 2–3 blocks, but each of those blocks still holds hundreds of other factors of the same layer.
   Cross-block scheduling alone is worth at most ×2.0 (62,274 → 30,970 factor-slots); same-block parallelism
   is the other ×369 (30,970 → 84).
3. **The paper's interface does not match the program on two points.** The paper's teleport layer is "a single
   layer of parallel ZZ PPMs" (`main.tex:763`); ours is ZZ, ZZ, XZ per Toffoli. The paper's fix-ups are "two
   layers of parallel ZZ or ZX measurements" (`main.tex:764`); as written in our `.qec` each fix-up layer has
   two PPMs on the same data logical, so the layers are commuting but not logically disjoint. A disjoint
   two-layer form exists (section 2.2) but needs a reordering pass. The paper itself says no low-overhead
   construction is known for mixed-type sets (`main.tex:439`, quoted in R1 as H6).
4. **The lookup fan-out and the phase fix-up do not need high-rate surgery.** The fan-out is one product
   operator `X_port · Π_j X_target_j` with up to 1,174 logicals of one block: a single high-weight PPM, i.e.
   S1 phase 2. With two-body disjoint PPMs only, it needs a GHZ detour over about 1,174 ancilla logicals. The
   phase fix-up is 32 layers of 32 logically disjoint, Z-type CZs on one block: t = 32, same type.
5. **Value (MODEL, on M3 unit costs).** From the planned state "M3 + S2 + S1 phase 2" (213–222 k d):
   t = 8 gives 27–44 k d, t = 64 gives 23–33 k d, t = 1,160 gives 22–32 k d. The gain saturates near t = 64,
   because what remains is serial: the unary-iteration tree (2.4–3.3 ks per lookup) and the fixed IQFT and
   coset preparation (3,630 d). On the adder alone t = 1,160 is worth ×630–2,570.
   Parallel surgery **without** S2 is worth ×32 at most: the 2,048 serial phase-fix-up passes remain.
6. **Ancilla, first order (MODEL).** For the widest group of 1,043 simultaneous Toffolis: the paper's formula
   gives 22–67 k qubits (γ = 1–3); an O(n) gadget on each of the 11 blocks touched gives 58–174 k; the sum of
   the measured operators' weights (the scale of a one-gadget-per-operator scheme) is 4.2 M; replicating today's
   one-Toffoli lowering is 25 M surgery ancillas plus 33 M qubits of one-logical-per-block ancilla blocks.

## 1. What a Toffoli is in the `.qec` (READ)

`qclaPLevel` (l. 7184–7487; `qclaGLevel` l. 7488–7791 and `qclaCLevel` l. 7792–8095 have the same body with
other operands; `qclaInitG` l. 6998–7150; the lookup node l. 8938–9087; `cuccaroMAJ` l. 8400–8548):

| Step | PPMs per Toffoli | Kind | `.qec` lines (PLevel, s = 1 arm) |
|---|---|---|---|
| CCZ state | `1 magic \|CCZ> -> LogicalAncilla[..3)`: three logical ancillas, each logical 0 of its own LP24 block | resource | 7189 |
| teleport | `Z[data a] Z[LA0]`, `Z[data b] Z[LA1]`, `X[data t] Z[LA2]` | 3 two-body, across a data block and an ancilla block; data factors Z, Z, X | 7193, 7201, 7209 |
| CCZ readout | `X[LA0]`, `X[LA1]`, `X[LA2]` (`merged1`) | 3 single-logical X on ancilla blocks | 7217, 7225, 7233 |
| fix-up CZ(b,t), `when c[46,48)` | `Z[b] Z[LA5]`, `X[LA5] X[t]`, `Z[LA5]` | 2 two-body + 1 single; fresh \|+> logical ancilla | 7241–7270 |
| fix-up CZ(a,t), `when c[94,96)` | `Z[a] Z[LA4]`, `X[LA4] X[t]`, `Z[LA4]` | same | 7271–7300 |
| fix-up CZ(a,b), `when c[142,144)` | `Z[a] Z[LA3]`, `X[LA3] Z[b]`, `Z[LA3]` | same | 7301–7330 |

- 15 PPMs per Toffoli when all three fix-ups fire (9 two-body, 6 single-logical). All are charged in the
  listing: 7.031 s in Full (report 10-05 §4.3), 1.2485 s in M3 (MODEL identity, section 4).
- Every merge is `rounds=24` with one check ancilla and 48 record bits (l. 7193–7194).
- The fix-ups are conditioned on the **teleport merge outcomes** (`c[46,48)`, `c[94,96)`, `c[142,144)` are the
  last bits of merges 0–2), so the fix-up layers need those outcomes decoded first. The paper's 3 τ_s
  (`main.tex:766`) has no term for this reaction.
- No PPM in the adder is a product of several data logicals. Each data factor is one logical qubit.

## 2. Demand per hot gadget

Block index of a logical qubit q is q / 1480 (`LogicData[(rv_database + q)/1480][… %1480]`).
"Factors in a block" counts the data-side factors of the PPMs of one layer that fall in one LP24 block; that is
the t a same-block primitive must supply for the layer to take one step.

### 2.1 Carry-lookahead adder `qclaRunwayAddC` → `qclaPieceAddC` → `qclaInPlace` (l. 8267–8302) (COUNTED)

Operand layout for the target register at `runBase` (alternates p and w, l. 9872): qb = runBase,
qa = runBase + 2086, qz = ancZone, qx = ancZone + 2087, stride 1. The layer sequence is InitG, InitP,
Carry (P s=1..10, G s=1..11, C s=10..0, P s=10..1), SumIn, InitP, CarryInv, InitP, InitG
(l. 8269–8276, 8135–8147); the script reproduces the index formulas of l. 7006–7022, 7193–7209, 7343–7359,
7497–7513, 7647–7663, 7801–7817, 7951–7967, 7159–7167, 8190–8198.

| Quantity | Value |
|---|---:|
| Toffoli layers / Toffolis | 84 / 20,758 |
| CX layers / CX | 4 / 8,339 |
| every layer on pairwise distinct logical qubits | yes (all 88 layers) |
| widest Toffoli layer (InitG) | 2,085 |
| Toffoli layers wider than 1,160 / wider than 580 | 2 / 10 |
| Toffoli layers with fewer than 5 Toffolis (paper's delay rule, `main.tex:768`) | 18 |
| Toffolis with all three operands in one LP24 block | 2,834 of 20,758 (13.7 %) |
| CX with both operands in one block | 0 of 8,339 |
| Toffoli layers where some block holds both Z-type and X-type factors | 78 of 84 (76 for register p) |
| data blocks touched by one layer | up to 6 |
| largest number of factors of one layer in one block | 1,480 (= all logicals of the block) |

Widest layers (gates; factors of one role in a block; factors of all three roles in a block; blocks):

| Layer | Gates | one role | all roles | blocks |
|---|---:|---:|---:|---:|
| InitG | 2,085 | 1,480 | 1,480 | 6 |
| InitP (CX) | 2,086 | 1,480 | 1,480 | 4 |
| P s=1 | 1,041 | 1,041 | 1,480 | 4 |
| P s=2 | 520 | 520 | 1,403 | 2 |
| P s=3 | 259 | 259 | 415 | 2 |
| P s=4 | 129 | 129 | 387 | 1 |
| G s=1 | 1,042 | 740 | 1,480 | 6 |
| G s=2 | 521 | 521 | 740 | 3 |
| G s=3 | 260 | 185 | 370 | 4 |

- Kind of PPM: two-body, one data logical × one logical of an ancilla block (CCZ output or fix-up \|+>).
  With today's `.qec` every logical ancilla is its own LP24 block, so the ancilla side is never same-block.
  If the CCZ outputs were packed into factory blocks as the paper assumes (`main.tex:776`), the ancilla side
  would become same-block as well, with up to P factors per factory block.
- Commutation and supports: within a layer all data factors are on distinct logical qubits, so the PPMs commute
  and have disjoint **logical** supports. Their **physical** supports overlap heavily: the LP24 representatives
  in the `.qec` header have weight X 124–1,486 (mean 442), Z 128–1,532 (mean 711); two random representatives
  share 111 (X) or 195 (Z) physical qubits on average; the union of 1,160 consecutive Z representatives covers
  4,176 of 5,278 qubits; a greedy search finds at most 1 (X) or 9 (Z) pairwise physically disjoint
  representatives among the 1,480 (COUNTED from l. 3827–6786). Disjoint conventional gadgets are therefore not
  an option on these representatives.
- Layers per step (COUNTED): with at most t factors per block at a time, the Toffoli layers need
  Σ_layers ⌈m_layer / t⌉ steps, m_layer = largest number of factors in one block:

  | t | 1 | 3 | 8 | 64 | 256 | 1,160 | 1,480 |
  |---|---:|---:|---:|---:|---:|---:|---:|
  | Toffoli steps | 30,970 | 10,350 | 3,908 | 534 | 174 | 98 | 84 |
  | CX steps | 5,920 | 1,976 | 740 | 96 | 24 | 8 | 4 |
  | most Toffolis in one step, G | 2 | 5 | 12 | 87 | 348 | 1,043 | 2,085 |

### 2.2 Fix-up layers of a Toffoli layer (READ + derivation)

As written (l. 7241–7330), the first PPMs of the three fix-ups are `Z[a]Z[LA5']`-style merges
`{Z_b Z_5, Z_a Z_4, Z_a Z_3}` and the second are `{X_5 X_t, X_4 X_t, X_3 Z_b}`. Each set commutes, but `a` is in
two PPMs of the first set and `t` in two of the second: **overlapping logical supports**. The paper's "two
layers" of logically disjoint PPMs (`main.tex:764`, `:753`) correspond to
layer 1 = `{Z_a Z_3, Z_b Z_5, X_4 X_t}`, layer 2 = `{Z_a Z_4, X_3 Z_b, X_5 X_t}`, which needs the middle fix-up
run X-merge first (ancilla prepared in \|0>, read in X). That reordering is not in our `.qec`; it would be a
pass with its own proof. Both layers mix Z-type and X-type data factors. The fix-up for a Toffoli fires with
probability ½ per CZ, so the layer content is known only at run time.

### 2.3 Lookup `unaryQROMSegCoh` (l. 8936–9280) (READ + COUNTED)

- **Tree node** (l. 8938–9246), 1,023 per lookup: one Toffoli (ctrl, addr bit, anc), two CX (ctrl → anc),
  then the uncompute: three `|Y+>` injections, a Z readout and a conditional CZ. All on the same three logical
  qubits, strictly one after another, and node after node by data dependency. No layer parallelism. A
  same-block primitive with t ≥ 3 (mixed type) would only collapse the Toffoli's own steps. Operands: ctrl is
  `ancBase + d` for every node but the root, so 1,022 of 1,023 nodes have all three operands in one address
  zone; 6 of the 418 zones straddle a block boundary on those 20 logicals.
- **Leaf fan-out** (l. 9247–9280): `for j < W: if T bit: CX(ctrl → target j)`, each as `Z[ctrl] Z[LA]`,
  `X[LA] X[target j]`, `Z[LA]`. 2,048 guarded CX from one control; 1,024 leaves. Targets are the W consecutive
  logicals from `runBase + 2086`: blocks {4: 1,141, 5: 907} for register w and {1: 874, 2: 1,174} for p.
  - The 2,048 `Z[ctrl] Z[LA_j]` merges all contain `ctrl`: commuting, **not** logically disjoint.
  - Semantically the leaf is one operator: `X[port] · Π_{j: T_j = 1} X[target j]`, a **product of up to 1,174
    logicals of one block** (two blocks in all), plus one `Z[ctrl] Z[port]`. That is one high-weight PPM per
    block, the object of S1 phase 2, and the kind of operator the paper's low-rate gadgets measure
    (`main.tex:209`: "P̄ is an arbitrary logical operator on the processor code"). The mask is a table bit, so
    the operator differs per address.
  - With logically disjoint two-body PPMs only: prepare one ancilla logical per selected target, entangle them
    by a ZZ chain (2 layers, each up to ⌈m/2⌉ wide, Z-type, same ancilla block), then m disjoint `X X` PPMs onto
    the targets (X-type on the data block): 2⌈⌈m/2⌉/t⌉ + ⌈m/t⌉ steps with m ≤ 1,174, and about 2,048 extra
    logical ancillas.

### 2.4 Unlookup `cxUnlookup` → `cxPhaseFixup` (l. 9771–9853) (READ + COUNTED)

- **Word-bit readout** (l. 9773–9837): for each of the W = 2,048 target logicals, three `|Y+>` injections
  (`Z[x_i] Z[LA]`, `X[x_i] Z[LA]`, `Z[x_i] Z[LA]`, each with an `X[LA]` readout) and one `Z[x_i]`. The bits are
  independent: four layers of up to 1,174 logically disjoint same-type PPMs per block (Z, X, Z, Z).
- **`maskedPhaseFlips`** (l. 9630–9769, after `grid-layers`): 2^5 layers, each 2^5 guarded CZs between
  `ppLow + r` and `ppHigh + (r + layer) mod 32`, each CZ as `Z[low] Z[LA]`, `X[LA] Z[high]`, `Z[LA]`.
  Per layer: 32 logically disjoint two-body PPMs, **all Z-type on the data side**, then 32 more. The 64 logicals
  are consecutive (`addrZone + 84k + 20 …`), in one block for 400 of 418 windows. This is the same-type,
  small-t case (t = 32).
- **It is called W = 2,048 times per unlookup** (l. 9844–9846, `when` on each word bit), which is the S2 item.
  The passes are serial because they act on the same 64 logicals.
- `powerProduct` / `powerProductRelease` (l. 9282, 9495): CX and `|Y+>` steps on the 64 logicals;
  0.03 % of the M3 lookup-addition.

### 2.5 Other gadgets

| Gadget | Where | Demand |
|---|---|---|
| `cuccaroMAJ` / `cuccaroUMA` (l. 8368, 8549), in `cosetPrepFromZero` | 2 × 174.4 d in M3 | ripple carry: serial by data dependency. Contains a three-body `X[LA] X[b] X[a]` (l. 8383), a product of two data logicals. Only the Toffoli's internal steps could be layered. |
| `cPrepMasked` (l. 8780–8814) | coset preparation | same shape as the lookup fan-out: one control, n masked targets → one product PPM (S1). |
| `copyWindowTo` (l. 8903–8935) | 4 × 5 CX per lookup-addition, 5.8 s of 1.33 Ms in M3 | 5 disjoint CX across blocks; negligible. |
| `cxIQFT` / `cxIQFTRead` (l. 9884–9955), `synthItemZ*`, `synthItemZZ*` (l. 6791–6997) | 3,281 d in M3 | controlled rotations `ppmrot Z[u]`, `Z[i]`, `Z[u]Z[i]` (l. 9888–9890); the ZZ items are three-body `Z[w0] Z[w1] Z[LA]` (l. 6915). All rotations of one target share that target: commuting, overlapping. No disjoint-layer demand as written. |
| final readout (l. 10008–10012) | 0.01 d | 4,173 single-logical Z; parallel over a block, or transversal. |

## 3. Summary of PPM kinds

| Kind | Where | Simultaneous per block if the primitive existed | Same block? | Covered by |
|---|---|---:|---|---|
| two-body, data × ancilla block, data factors of mixed type (Z, Z, X), logically disjoint | adder Toffoli teleport layers | up to 1,480 (all logicals of a block) | yes, up to 6 blocks at once | not by a same-type scheme; `main.tex:439` says no general low-overhead construction is known |
| two-body, mixed ZZ / XZ / XX, disjoint only after reordering | adder fix-up layers | up to 1,480 | yes | as above, plus a reordering pass |
| two-body, data control Z × ancilla, data target X × ancilla | adder CX layers (InitP, SumIn) | 1,480; a block holds only controls or only targets in most cases | controls and targets in different blocks | same-type per block |
| two-body, all Z-type on data, disjoint | `maskedPhaseFlips` grid layer | 32 | yes | same-type scheme (the regime `main.tex:778` cites for γ ≈ 1–2) |
| two-body / single, same type, disjoint | word-bit readout | 1,174 | yes | same-type scheme |
| one product of many X logicals of one block | lookup leaf, `cPrepMasked` | 1 operator of up to 1,174 logicals | yes | low-rate single-operator gadget (S1 phase 2), not high-rate surgery |
| commuting, overlapping on one logical | lookup leaf as written, fix-up layers as written, IQFT rotations | — | yes | needs rewriting into one of the rows above |

## 4. Runtime MODEL at the RSA-2048 point

All figures in this section are a MODEL. Program time = (lookup + adder + unlookup + 4 copies) × 506,616 + fixed,
which reproduces the M3 breakdown exactly (7,783,794 d) and the installed one to 140 d (64,133,668 against 64,133,806 d).

### 4.1 Unit costs of M3 (the M3 listing is not installed, so these are derived, not read)

| Unit | Value | How |
|---|---:|---|
| logical CX | 0.2883 s | `copyWindowTo` 1.44129 s / 5 (same identity on Full gives 1.567 s against 1.576 s read) |
| Toffoli | 1.2485 s | (adder 28,319.15 s − 8,339 CX) / 20,758 |
| scale Full → M3 | 5.467 | 1.576 / 0.2883; used for the three units below |
| tree node | 3.21 s (tree 3,284 s) | 17.549 s / scale |
| word-bit readout; power products | 1.338 s; 405 s | 7.317 s, 2,216 s / scale |
| fused fan-out member | 36.1 ms | (lookup 79,030.6 s − tree) / (1,024 × 2,048) |
| phase-fix-up CZ slot | 0.580 s | (unlookup 1,219,499.7 s − readout − power products) / (2,048 × 1,024); it is 2 × CX, so the doubled exclusive-arm pitch is still present |
| τ_hi | 0.144 s | CX / 2: one two-body PPM with its share of patch preparation and readout |
| τ_lo | 0.036 s | the fused member: 24 bare rounds of a fan-ladder merge |
| fixed | 3,630 d | 2 coset preparations 348.9 d + IQFT 3,281.1 d + Hadamards and readout 0.17 d |

### 4.2 Formulas

- t = largest number of PPM factors on one LP24 block that run at the same time.
- Adder(t) = (Σ_Toffoli layers ⌈m_l / t⌉) · 3τ + (Σ_CX layers ⌈m_l / t⌉) · 2τ, with τ in [τ_lo, τ_hi]:
  a Toffoli step is the paper's three PPM layers (`main.tex:766`), a CX step two. The reaction between teleport
  and fix-ups, the CCZ readouts and the factory are not charged (they are not in the paper's 3 τ_s either).
- Unlookup(t) = passes · 32 · ⌈32 / t⌉ · 0.580 s + ⌈1,174 / t⌉ · 1.338 s + 405 s; passes = 2,048, or 1 with S2.
- Lookup:
  - S1 phase 2: tree + 1,024 × (0.3 … 1.8 s). The upper end is the S1 design's 4–9 s per address
    (`plan_2026_10_05/S1_fanout_shared_blocks.md`, "Phase 2") divided by the scale 5.467; the lower end is one
    CX-equivalent.
  - parallel PPMs without phase 2 (GHZ form of 2.3): tree′ + 1,024 × (2⌈587 / t⌉ + ⌈1,174 / t⌉) · τ.
  - tree′ = tree − 1,023 × (1.2485 s − 3 τ_hi) for t ≥ 3: only the node's Toffoli is layered.
- Fixed part unchanged in every row.

### 4.3 Results (seconds per lookup-addition; program in days)

| Scenario | Lookup | Adder | Unlookup | Lookup-addition | Program | vs M3 | vs 97 d |
|---|---:|---:|---:|---:|---:|---:|---:|
| (i) installed listing (Full), COMPILED | 3,323,953 | 928,798 | 6,683,662 | 10,936,445 | 64.13 M | — | 661,000 |
| (i) M3 (unaccepted), COMPILED | 79,031 | 28,319 | 1,219,500 | 1,326,855 | 7,783,794 | 1 | 80,245 |
| (i+) M3 + S2 | 79,031 | 28,319 | 3,740 | 111,096 | 655,052 | 11.9 | 6,753 |
| (ii) M3 + S1 phase 2 only | 3,591–5,127 | 28,319 | 1,219,500 | 1.251–1.253 M | 7.34–7.35 M | 1.06 | 75,700 |
| (ii+) M3 + S2 + S1 phase 2 | 3,591–5,127 | 28,319 | 3,740 | 35,656–37,192 | 212,702–221,709 | 35–37 | 2,193–2,286 |
| (iii-a) M3 + parallel only, t = 8 | 13,360–45,987 | 477–1,903 | 152,646 | 166–201 k | 0.98–1.18 M | 6.6–7.9 | 10,100–12,200 |
| (iii-a) t = 64 | 3,891–8,205 | 65–259 | 38,442 | 42.4–46.9 k | 252–279 k | 28–31 | 2,600–2,870 |
| (iii-a) t = 256 | 2,856–4,072 | 21–82 | 38,423 | 41.3–42.6 k | 246–253 k | 31–32 | 2,530–2,610 |
| (iii-a) t = 1,160 | 2,597–3,039 | 11–45 | 38,419 | 41.0–41.5 k | 244–247 k | 32 | 2,520–2,550 |
| (iii-b) M3 + S2 + parallel, t = 8 | 13,360–45,987 | 477–1,903 | 676 | 14.5–48.6 k | 89–288 k | 27–88 | 915–2,970 |
| (iii-b) t = 64 | 3,891–8,205 | 65–259 | 449 | 4.4–8.9 k | 29.5–55.9 k | 139–264 | 304–577 |
| (iii-b) t = 256 | 2,856–4,072 | 21–82 | 431 | 3.3–4.6 k | 23.1–30.5 k | 255–338 | 238–315 |
| (iii-b) t = 1,160 | 2,597–3,039 | 11–45 | 427 | 3.0–3.5 k | 21.5–24.2 k | 321–363 | 221–250 |
| (iii-c) M3 + S2 + S1 phase 2 + parallel, t = 8 | 2,756–4,292 | 477–1,903 | 676 | 3.9–6.9 k | 26.6–44.0 k | 177–293 | 274–453 |
| (iii-c) t = 64 | 2,756–4,292 | 65–259 | 449 | 3.3–5.0 k | 22.8–33.0 k | 236–341 | 235–340 |
| (iii-c) t = 256 | 2,756–4,292 | 21–82 | 431 | 3.2–4.8 k | 22.5–31.8 k | 244–346 | 232–328 |
| (iii-c) t = 1,160 | 2,756–4,292 | 11–45 | 427 | 3.2–4.8 k | 22.4–31.6 k | 246–348 | 231–326 |

S1 phase 2 on the installed listing instead of M3: 64.13 → 44.75 M d (×1.43; report 10-05 §5, MODEL).

Reading the table:
- **S1 phase 2 alone is ×1.06 on M3**, because M3 is 92 % unlookup. With S2 it is ×3.0–3.1 (655 k → 213–222 k d).
- **Parallel surgery alone is capped at ×32** by the 2,048 serial fix-up passes. S2 is a precondition for it
  to matter.
- **On top of S2 + S1 phase 2, parallel surgery is worth ×4.8–8.3 at t = 8 and ×6.7–9.9 at t = 1,160.**
  The adder itself drops from 28,319 s to 477–1,903 s (t = 8), 65–259 s (t = 64), 11–45 s (t = 1,160).
- **t = 64 is within 2–5 % of t = 1,160** at the program level. The remainder is serial: the unary tree
  (2.4–3.3 ks of the 3.2–4.8 ks lookup-addition) and the fixed 3,630 d. The paper leaves the lookup uncosted
  (`main.tex:751`, quoted in R1 as T21), which is item A3 of the 10-05 report.
- With parallel PPMs but no product PPM (iii-b), the lookup needs t ≥ 256 to match S1 phase 2, and about 2,048
  more logical ancillas. The product PPM is the better primitive for the fan-out.
- For scale: 84 Toffoli layers × 3 τ_s + 4 CX layers × 2 τ_s at the paper's τ_s = 13.33 ms is 3.47 s per
  addition, 20.3 d for the 506,616 additions. Our τ is 2.7–10.8 × that (items S4/S5 and A2 of the 10-05 report).

### 4.4 What the model leaves out

- The time and qubits of producing G CCZ states per step (today: "0 % waiting for magic states", report §4.2;
  the paper charges 8 × 15 × n_batch cycles per batch, `main.tex:763`).
- The decode between the teleport layer and the fix-up layers.
- Whether a layer with ⌈m/t⌉ > 1 can be cut into steps without extra idle rounds on the waiting logicals.
- Any change of rounds per merge when t operators are measured at once (the merged code's distance is the
  subject of R2/R3).
- The τ range is wide (×4) because M3's merge time is derived from two different identities, not read.
- The fix-up reordering of 2.2 and the GHZ form of 2.3 are sketches, not verified circuits.

## 5. Ancilla, first order (MODEL)

G = most Toffolis in one step (table in 2.1). The teleport layer of such a step is 3G two-body PPMs; the two
fix-up layers are up to 3G each.

| t | G | logical-ancilla blocks today (6 blocks per Toffoli) | packed in LP24 blocks ⌈6G/1480⌉ | surgery ancilla, today's Toffoli × G | paper γ·6G/r, γ = 1 / 2 / 3 | γ·n on each touched block | Σ operator weights |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 31,668 | 5,278 | 24,029 | 21 / 43 / 64 | 36,946 / 73,892 / 110,838 (7 blocks) | 3,995 |
| 8 | 12 | 380,016 | 5,278 | 288,348 | 257 / 514 / 770 | same | 47,938 |
| 64 | 87 | 2,755,116 | 5,278 | 2,090,523 | 1,862 / 3,723 / 5,585 | same | 347,548 |
| 256 | 348 | 11,020,464 | 10,556 | 8,362,092 | 7,446 / 14,893 / 22,339 | 42,224 / 84,448 / 126,672 (8 blocks) | 1,390,190 |
| 1,160 | 1,043 | 33,029,724 | 26,390 | 25,062,247 | 22,317 / 44,635 / 66,952 | 58,058 / 116,116 / 174,174 (11 blocks) | 4,166,576 |

Columns:
- **today**: each `LogicalAncilla` index is logical 0 of its own LP24 block (5,278 qubits); a Toffoli uses 3
  for the CCZ outputs and 3 for the fix-up \|+> states. The surgery column is 24,029 live ancillas per Toffoli
  trip (report 10-05 §6.2: CCZ patch 15,834 + workspace 257 + two round bands 7,644 + 294).
- **packed**: the same 6G logical ancillas at LP24's rate, which the paper assumes (`main.tex:776`).
- **paper**: γ(6P/r) with r = 1480/5278 = 0.280 (`main.tex:778`). At P = 1,160 exactly: 24,821 γ, i.e.
  24.8 k / 49.6 k / 74.5 k (the paper uses r = 30 %: 23,200 γ).
- **γ·n per touched block**: an ancilla system of size γ·5,278 on each of the up to 6 data blocks of a layer and
  each packed ancilla block. This is the "ancilla bounded by the code size" definition of `main.tex:439` (R1 H5)
  applied per block. It does not shrink with small G: 37–111 k even for one Toffoli per block.
- **Σ operator weights**: G · (2 · 710.5 + 442.3) for the data factors plus 3G · 710.5 for the ancilla-side
  factors, the scale of a scheme whose ancilla grows with the total weight of the measured operators (the
  Õ(kω) bound quoted at `main.tex:439`, here with mean weights and no log factor). At the heaviest
  representative (1,532) it is 9.6 M for G = 1,043. Against the paper's 44.6 k at γ = 2 this is ×93.
- Extraction: today each merge takes a fresh 3,822-qubit band; a parallel layer over B blocks needs B bands
  per round, 3,822 · (6 + ⌈6G/1480⌉) = 27–42 k. Not in the table.
- Syndrome data scales with the bands and the surgery ancillas; no figure is given here because it depends on
  the construction (R2).

For the other gadgets: a `maskedPhaseFlips` layer needs 32 logical ancillas (one packed block, or 32 blocks
today) and a same-type gadget on one or two blocks; the word-bit readout needs up to 1,174 `|Y+>` logical
ancillas per step, three times; the GHZ fan-out needs up to 2,048 logical ancillas.

## 6. What this means for the design (for R-design and the reviewers)

1. Two different primitives are in demand, and they should not be merged into one feature:
   - **a product PPM** `P_port · Π_{v ∈ S} X_{L(v)}` on one block with a run-time mask (lookup leaf,
     `cPrepMasked`): S1 phase 2; one operator, low-rate surgery;
   - **a set of t logically disjoint PPM factors on one block measured together** (adder layers, fix-up grid,
     word readout): the high-rate primitive.
2. The high-rate primitive is needed in two grades:
   - same-type, small t (32 for the phase fix-up; a few for one Toffoli's fix-ups);
   - mixed-type, t up to k = 1,480 on a block (adder), on up to 6 data blocks in the same step.
   The second grade is the one the paper has no construction for.
3. Most of the program-level gain is reached by t ≈ 64 (MODEL). A design that supports a moderate t with a
   verified check may be a better first target than t = 1,160.
4. The adder demand as written overlaps on logical qubits in the fix-up layers. Either the primitive accepts
   commuting sets with shared logical factors, or a reordering pass (section 2.2) comes first.
5. Without S2 the unlookup hides every other gain. Without packing of logical ancillas (one logical per block
   today) the space cost of any parallel step is G × 31,668 qubits before any surgery ancilla.

## 7. Open points and limits of this note

- The M3 `.qec` and `.sysprog` were not available to read; M3 unit costs are identities on the breakdown plus a
  scale factor. Replace them with read values when M4 is installed.
- "Not found" in the paper: a per-layer count of PPMs, the type of the teleport PPM on a Toffoli target, and any
  statement on fix-up layers sharing a data logical.
- The physical-overlap statistics are for the representatives printed in the `.qec` header, not for a
  low-weight basis (the paper's is "in preparation", `main.tex:450` per R1).
- Counts are for the paper point only; other points change the block boundaries, not the layer structure.
