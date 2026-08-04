# PLAN — QCLA and the Cain–Xu time-efficient architecture (arXiv:2603.28627, App. F)

**Goal.** Actually build the quantum carry-lookahead adder (Draper–Kutin–Rains–Svore,
quant-ph/0406142) as a parametric `Circ` program in this repo's existing program layer, prove it
semantically correct, extract its *real* Toffoli-layer width histogram, and use that to test — not
assume — the Cain–Xu time-efficient resource estimate (`P = 1160`, ~102,000 qubits, 97 days).

**Status of the target.** `FormalRV/Audit/CainXu2026/` currently audits the *space-efficient* and
*balanced* architectures. The **time-efficient architecture (App. F) is not modelled at all**;
`LPNeutralAtomLedger.lean` mentions 97 days only in prose (`F4_rsa_runtimes_in_days`). So this is
fresh territory, not a re-audit.

---

## 0. Ground truth — exactly what Cain–Xu claim (line-cited)

All from `Library/2603.28627/source/main.tex`.

| # | Claim | Cite |
|---|---|---|
| C1 | Replacing linear-depth ripple-carry with log-depth QCLA is used **"as a proxy" for the speedup of the full circuit** | 751, 228 |
| C2 | QCLA is **`≈ 4 log(n)` parallel Toffoli layers for BOTH controlled and uncontrolled** adders | 760 |
| C3 | Ripple-carry is `≈ 1n` (uncontrolled) and `≈ 2n` (controlled) Toffoli layers | 760 |
| C4 | Clifford cost of QCLA is "at most six layers of CNOTs in the entire adder" and is **neglected** | 760 |
| C5 | Extra logical qubits for QCLA = **`n − 2 log(n)`**, added to the GE2021 logical-qubit count | 774 |
| C6 | Per-Toffoli-layer time = gate teleport + CZ fixup = **`3 τ_s = 2d`**, `d = 20` | 762 |
| C7 | Per step, Toffolis executed = `min(P, remaining in current layer)`; new batch produced when consumed | 762 |
| C8 | Magic production time per batch of `P` = **`8 × 15 n_batch` τ_s**; RSA uses `n_batch = 2`, `P ∈ {100, 1160}` | 762, 780 |
| C9 | Ripple time model: `(2d/3)·25n` (uncontrolled), `(2d/3)·2·15n` (controlled); speedup = ratio to QCLA depth, **averaged** over the two | 780 |
| C10 | "Similar linear-to-logarithmic-depth reductions are **also possible** in lookup tables" — assumed, not constructed | 751 |
| C11 | "Our goal is **not to specify concrete circuits or instruction sets**" | 755 |

Draper's own figures (to be transcribed in M0, currently only *placeholders* live in
`FormalRV/Framework/PaperClaims.lean:554`):

| variant | ancillas | Toffolis | Toffoli depth | at `n = 2048 (k = 11)` |
|---|---|---|---|---|
| out-of-place | `n − k − 1` | `5n − 3k − 4` | `2k + 2` | 2036 / 10203 / **24** |
| in-place | `2n − k − 2` | `10n − 9k − 7` | `4k + 3` | 4083 / 20374 / **47** |

**Immediate arithmetic tension to nail down in M0** (a paper-level finding, if it survives):
C5's ancilla figure `n − 2log n = 2026` sits within 0.5 % of the **out-of-place** count (2036) and is
**2.02× short** of the **in-place** count (4083); while C2's depth `4 log n = 44` matches the
**in-place** figure (47) and is `1.8×` the out-of-place figure (24). The two quoted numbers appear to
come from **different Draper variants**. If out-of-place is meant, an extra `n`-qubit output register
is also uncounted and the depth should be `≈2 log n`; if in-place is meant, the ancilla count is short
by `≈ n`. Either way the App. F processor-size input is wrong by `~n = 2048` logical qubits.

---

## 1. What exists in this repo (survey result — reuse, do not rebuild)

| asset | path | use |
|---|---|---|
| `Circ` / `GExpr` parametric gate language | `FormalRV/Shor/Program/GateLang.lean` | **the** syntax; `Circ.applyNat`, `Circ.toGate`, `Circ.instantiate` |
| Gadget-library idiom (`GadgetEnv`, named params, `embed` for placement) | `FormalRV/Shor/Program/Gadgets.lean` | template for `qclaGadgets` |
| Symbolic parametric cost walk `Circ.costSymN` + soundness | `FormalRV/Shor/Program/CostSym.lean` | Toffoli count as a closed form in `n` |
| `Cost` vector with a dedicated `toff` field | `GateLang.lean:1038` | headline metric |
| Adequacy template: unitary + value + input coverage | `FormalRV/Shor/ProgramAdapters/GE2021/Adder/Adequacy.lean:100` (`progAdder_unitary_acts_as_addition`, `coverState`) | **copy this shape exactly** for QCLA |
| ASAP critical-path scheduler on `Gate` | `FormalRV/Arithmetic/ObliviousRunwayAdder/ParallelDepth/Scheduler.lean:50` | seed for the layering module (but it is all-gate depth, not Toffoli-layer widths) |
| Capacity-`K` greedy scheduler + layer-count theorems | `FormalRV/PauliRotation/Compiler/SchedulerK.lean` | the `P`-capacity batching analogue |
| Verified 50/50 lookup-vs-adder split for the RSA schedule | `FormalRV/Audit/CainXu2026/ResourceCheck.lean` (`cainxu_50_50_supported_by_full_schedule`) | **the Amdahl lever** — already proved, just needs to be pointed at C10 |
| Finding-ledger idiom (`F1…F4`, `#verify_clean` gate) | `FormalRV/Audit/CainXu2026/LPNeutralAtomLedger.lean` | template for the App. F ledger |
| GE2021 frozen windowed program + its cost ledger | `FormalRV/Shor/Program/GE2021Paper.lean` | the recompilation target |

**What does not exist and must be built** (this is the load-bearing new infrastructure):

- `Circ` has **no qubit-support function and no Toffoli-layer notion**. `CircGround.depth` is
  *structural* AST depth, not circuit depth. There is no `layerWidths`, no `maxLayerWidth`, no
  `batchCount`. Everything in §3-M3 is new.

---

## 2. Traps this repo has already paid for (from the memory index — respect these)

1. `Circ.expand` is **not capture-safe**; use `Circ.instantiate` (which literalises args). Under-fuelling
   `expand` is *silent* and makes downstream claims vacuous.
2. `Circ.toGate` **drops `ctrl`** (`GateLang.lean:296`) and `denote` erases five constructors. The Gate
   rail is only sound for the *uncontrolled* adder. Audit the subject term, never the body.
3. `costSymN` returns `none` for `CCX` under a quantum control (`xCtrlSym 3`). So a controlled QCLA
   written as `.ctrl c (CCX …)` **has no cost and no Gate image** — the controlled adder must be built
   explicitly with a fan-out/uncompute discipline. This is a feature: it forces G1 to be honest.
4. Gadget binder convention: bodies bind only `k, b, w, s, r`; no gadget *parameter* may use those
   names. The QCLA tree wants indices `t` (level) and `m` (node) — rename into the allowed set or
   extend the convention deliberately and document it.
5. A width bound of the form `∀ k, wire k < dim` is **vacuous when the wire grows**. State the ancilla
   footprint as an explicit finite set with an injectivity proof, not as a `<` on an unbounded map.
6. No `decide` / `native_decide` in semantic theorems. Arithmetic-only rows must be marked `➗`.
7. A checker clause only ever instantiated at a permissive constant has never rejected anything —
   §M3 must ship an **attributable negative control** (a deliberately mis-layered program the
   disjointness checker rejects).

---

## 3. Milestones

### M0 — Claim transcription and the paper's own arithmetic  *(small, high value, do first)*

**New:** `FormalRV/Audit/CainXu2026/TimeEfficientClaims.lean`
**Edit:** `FormalRV/Framework/PaperClaims.lean` — replace the two `draper_2006_*` placeholders with the
real formulas for both variants.

- Fetch/transcribe Draper et al. quant-ph/0406142 into `Library/` (it is not currently there); pin the
  ancilla / Toffoli / depth formulas per variant with page cites.
- Encode C1–C11 as `def`s and reproduce the paper's own numbers: the 387.9× / 465.5× / ~427× average
  speedup implied by C9 + C2, the `n − 2log n = 2026` ancilla figure, the `4 log n = 44` depth.
- **Deliverable finding G5 (below):** a machine-checked statement that C5 and C2 cannot both come from
  the same Draper variant.

**Done when:** the App. F number chain is reproducible from the paper's own stated inputs, or the
place it is *not* reproducible is named.

---

### M1 — The classical prefix spec  *(pure Nat/Bool, no circuits)*

**New:** `FormalRV/Arithmetic/CarryLookahead/Prefix.lean`

```lean
def prop (a b : Nat → Bool) (i j : Nat) : Bool      -- p[i,j)
def gen  (a b : Nat → Bool) (i j : Nat) : Bool      -- g[i,j)

theorem prop_split : i < k → k < j → prop a b i j = (prop a b i k && prop a b k j)
theorem gen_split  : i < k → k < j → gen a b i j = xor (gen a b k j) (gen a b i k && prop a b k j)
theorem gen_prop_disjoint : ¬ (gen a b k j && prop a b k j)      -- justifies OR ⇒ XOR
theorem carry_eq_gen_zero : carry a b j = gen a b 0 j
theorem sum_eq : decode (sumBits a b) n = (decode a n + decode b n) % 2^n
```

Spec-first, per the repo's standing rule: **fix the spec before proving**. `gen_prop_disjoint` is the
one that licenses the Toffoli implementation (`⊕=` rather than `∨=`); if it is wrong, every G-round is
wrong.

**Done when:** the four identities are proved with no hypothesis beyond `i < k < j`, and `sum_eq` is
stated on the same `decodeReg` the repo's Cuccaro adder uses.

---

### M2 — QCLA as a parametric `Circ` program

**New:** `FormalRV/Arithmetic/CarryLookahead/QCLALayout.lean`, `QCLADef.lean`

- **Layout.** Unlike Cuccaro (interleaved `a_i, b_i` at `q+2i+1 / q+2i+2`), QCLA needs contiguous
  blocks: `A | B | Z | ancilla`, with the ancilla addressed by `(t, m)` (tree level, node). Define
  `ancAt : GExpr → GExpr → GExpr` in `GExpr` arithmetic (it has `div`, `mod`, `pow` — sufficient), and
  prove `ancAt` **injective on the live index set** and **disjoint from `A ∪ B ∪ Z`**. This is the
  file that either makes or breaks everything downstream; do not defer it.
- **Gadgets.** `qclaGadgets : GadgetEnv` in the `Gadgets.lean` idiom:
  `pRound t`, `gRound t`, `cRound t`, `pRoundInv t`, then `qclaOutOfPlace n`, `qclaInPlace n`.
  Each round is a `forRange` over the nodes at that level — parametric in `n`, one definition, no
  per-`n` unrolling.
- Register the library so `Circ.instantiate` (never `expand`) inlines it.

**Done when:** `qclaInPlace 2048` instantiates, `Circ.costSym` returns `some`, and `#eval` of the
Toffoli count matches Draper's `10n − 9k − 7 = 20374`. A mismatch here is a construction bug, not a
paper finding — resolve it before M3.

---

### M3 — Toffoli-layer extraction  *(the new core infrastructure)*

**New:** `FormalRV/Shor/Program/Layering.lean`

```lean
def Circ.toffoliSites : VarEnv → Circ → List (Nat × Nat × Nat)   -- CCX triples, in program order
def Circ.suppAt       : VarEnv → Circ → List Nat
def asapLayers    : List (Nat × Nat × Nat) → List (List (Nat × Nat × Nat))
def layerWidths   : List (List α) → List Nat
def toffoliDepth  (c : Circ) : Nat                                -- = (asapLayers …).length
def maxLayerWidth (c : Circ) : Nat
def batchCount (P : Nat) (ws : List Nat) : Nat := (ws.map (fun w => (w + P - 1) / P)).sum
```

Theorems, in dependency order:

1. `layers_pairwise_disjoint` — every layer's Toffolis have pairwise-disjoint supports. *Legality.*
2. `layers_preserve_order` — the flattened layering is a valid reordering of the original list
   (each Toffoli's predecessors on shared wires stay earlier). *Semantics-preservation of the schedule.*
3. **`sum_layerWidths_eq_toffCount`** — `(layerWidths (asapLayers (toffoliSites env c))).sum` equals
   the `toff` field of `Circ.costSymN`'s evaluation. **This is the anti-vacuity link**: without it the
   histogram could be about a different circuit than the cost ledger.
4. `batchCount_ge_length` and `batchCount_eq_length_iff_all_widths_le_P` — the exact condition under
   which the paper's "time = depth × 3τ_s" model is correct.
5. **Negative control:** a hand-built program with two Toffolis sharing a wire in one layer, and a
   proof that the disjointness checker **rejects** it. Attributable — name the shared wire.

**Done when:** (1)–(5) are `#verify_clean`, and `toffoliDepth (qclaInPlace n)` evaluates. Reuse
`ParallelDepth.tick/sched/maxOver` where the proofs transfer; do not re-derive the fold-max algebra.

---

### M4 — Semantic correctness of the adder

**New:** `FormalRV/Arithmetic/CarryLookahead/QCLACorrectness.lean`, `QCLAUnitary.lean`

Mirroring `progAdder_unitary_acts_as_addition` exactly:

```lean
theorem qcla_tree_invariant (t m : Nat) : ...
  -- after level t, the ancilla at (t,m) holds prop/gen of [2^t·m, 2^t·(m+1))
theorem qcla_acts_as_addition (env n) (f) (hanc : ancillasClean f) :
    uc_eval (Gate.toUCom dim (Circ.toGate env (qclaInPlace n))) * f_to_vec dim f
      = f_to_vec dim (Circ.applyNat env (qclaInPlace n) f)
  ∧ decodeReg B n (Circ.applyNat env (qclaInPlace n) f)
      = (decodeReg A n f + decodeReg B n f) % 2 ^ n
theorem qcla_ancillas_clean : ∀ w ∈ ancillaSet n, Circ.applyNat env (qclaInPlace n) f w = false
theorem qcla_coverage : ∀ a b < 2^n, ∃ f, ancillasClean f ∧ decodeReg A n f = a ∧ decodeReg B n f = b
```

`qcla_ancillas_clean` is the one the P⁻¹-rounds exist for; without it the adder is not the intended
unitary and every resource number is about a different circuit. `qcla_coverage` is the
non-vacuity obligation the Cuccaro adequacy file already pays — pay it here too.

**Done when:** all four are `#verify_clean`, with the only hypothesis being ancilla cleanliness.

---

### M5 — The controlled adder  *(gap G1, the paper's least-supported claim)*

**New:** `FormalRV/Arithmetic/CarryLookahead/QCLAControlled.lean`

Draper constructs **no** controlled QCLA; C2 asserts `≈4 log n` for it anyway. Build it and measure:

- Naive route: control every Toffoli on the same wire `c`. Then `costSymN` returns `none` (three
  controls exceed `Gate`), *and* every nominally parallel Toffoli shares `c`, so
  `asapLayers` collapses to depth = Toffoli **count**. Prove that: `maxLayerWidth (naiveCtrl …) = 1`.
  This is a clean, machine-checked refutation of the naive reading of C2.
- Honest route: coherent fan-out of `c` into a `w`-wide cat register, controlled rounds against
  distinct copies, uncompute. Count the added CNOT layers, cat-register qubits and the extra Toffoli
  depth; compare against C4's "at most six layers of CNOTs, neglected".

**Done when:** both routes are constructed, `toffoliDepth` and `maxLayerWidth` computed for each, and
the delta against `4 log n` is a theorem.

---

### M6 — Modular arithmetic  *(gap G3)*

**New:** `FormalRV/Arithmetic/CarryLookahead/QCLAModular.lean`

Shor needs `x ↦ a·x mod N` for arbitrary odd `N`, not `+ mod 2^n`. Compose from the M2/M5 pieces the
standard modular adder (add; compare vs `N`; conditional subtract; uncompute the flag), reusing
`FormalRV/Arithmetic/ControlledModAdd/` and `FormalRV/Arithmetic/Cuccaro/CuccaroModReduce.lean`
structure. Then **measure** the composite depth. Expectation to be confirmed or refuted:
`≈ 3–4 × 4 log n`, not `4 log n`. Whatever it is, it is the number App. F should have used.

---

### M7 — Recompilation and the verdict

**New:** `FormalRV/Audit/CainXu2026/QCLARecompilation.lean`,
`FormalRV/Audit/CainXu2026/TimeEfficientLedger.lean`

1. Take the frozen GE2021 windowed program (`FormalRV/Shor/Program/GE2021Paper.lean`,
   `ge2021FullShor`) and substitute the QCLA modular adder into the `lookup → add → unlookup` kernel.
2. Recompute, from the AST via `costSym` + `Layering`, all six quantities:
   `T_count`, `{w_ℓ}`, `toffoliDepth`, `N_logical`, `B_1160 = Σ_ℓ ⌈w_ℓ/1160⌉`, and total time under
   C6 + C8.
3. Compare against App. F's implied `4 log n × 3τ_s` model and the 97-day / 102,000-qubit point.
4. Ledger the deltas as `T1…T8` in the `LPNeutralAtomLedger` idiom, each `#verify_clean`.

---

## 4. Gap register — what we expect to find, stated as checkable claims

Each is a *hypothesis to test*, not a conclusion. Several may dissolve on contact with the real
circuit; that outcome is also a result.

| id | Claim under test | How M-step settles it |
|---|---|---|
| **G1** | C2's `4 log n` for the **controlled** adder has no construction behind it | M5: build both routes, measure |
| **G2** | Toffoli count rises `~2n → ~10n` (5×); with finite `P` the binding quantity is `Σ⌈w_ℓ/P⌉` and the magic-production term `8·15·n_batch τ_s`, not depth | M3 + M7 |
| **G3** | `4 log n` is the depth of *integer* addition; Shor needs mod-`N`, whose composite depth is a multiple of it | M6 |
| **G4** | **Amdahl.** The repo has *already proved* the RSA schedule is ~50/50 lookup/adder (`cainxu_50_50_supported_by_full_schedule`). If lookup is not equally parallelised (C10 assumes, does not construct), total speedup `≤ 2` regardless of adder depth — against a claimed `~427×` | M0 + M7, mostly arithmetic on an existing theorem. **Cheapest high-value result in the plan; consider pulling it forward.** |
| **G5** | C5's ancilla count and C2's depth come from **different Draper variants**; the processor size is short by `≈ n = 2048` logical qubits | M0 |
| **G6** | Register liveness/reuse (which GE2021 registers become QCLA carry ancillas, and when) is asserted, never scheduled | M7 |
| **G7** | `max_ℓ w_ℓ = 2048 > P = 1160` for the initial G-round, so even the paper's own C7 batching rule gives `> 4 log n` steps | M3 (direct evaluation) |
| **G8** | The GE2021 window parameters `(c_exp, c_mul, c_sep, c_pad)` were jointly optimised around ripple carry; they are not re-optimised after the substitution | M7 |

**Fairness constraint (hold to this).** C11 says the authors explicitly disclaim specifying concrete
circuits, and C1 says "proxy". The finding cannot be "they lied"; it is "here is what the proxy costs
when the circuit is actually built", with the delta quantified. G5 and G7 are the only ones that would
be errors *within the paper's own stated model*; the rest are the price of the proxy.

---

## 5. Sequencing and effort

```
M0 ──┬─→ M1 ─→ M2 ─→ M4
     │           └──→ M3 ─→ M5 ─→ M6 ─→ M7
     └─→ G4 (Amdahl, standalone — days not weeks)
```

- **M0 + G4 first.** They are cheap, need no new circuits, and either one alone is a publishable
  observation. G4 in particular rides a theorem that already exists.
- **M3 is the long pole** and is reusable far beyond this task — the repo has no circuit-depth notion
  on `Circ` at all. Budget accordingly.
- M5/M6 are where the estimate most plausibly moves by a large factor.

## 6. Definition of done

- `qclaInPlace` / `qclaOutOfPlace` / `qclaControlled` / `qclaModAdd` exist as parametric `Circ`
  programs in the shipped gadget library, instantiate at `n = 2048`, and are `costSym`-countable.
- Value correctness, ancilla cleanliness, unitary faithfulness and input coverage are `#verify_clean`
  for the uncontrolled in-place adder at all `n`.
- `Layering.lean` ships with the disjointness theorem, the `Σ w_ℓ = toff` link, and an attributable
  negative control.
- `B_1160` for the recompiled RSA-2048 modexp is a computed number, derived from the AST, with the
  ledger stating exactly which App. F inputs it contradicts and by how much.
- Every headline is `#verify_clean`; every arithmetic-only row is marked `➗`; no `sorry`, no new
  `axiom`, no `decide` inside a semantic theorem.
