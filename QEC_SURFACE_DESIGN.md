# THE QEC SURFACE — design, after six worked examples

**2026-08-22.** Design for the `.qec` source language, rewritten after every earlier version was
refuted by a worked example. Each section says which example forced it.

**Method, at the owner's instruction:** state the resource first from the papers or from the
formula, *then* evaluate the tree and compare. Six examples; **four predictions refuted**, and every
refutation changed the design.

---

## §1 THE LAYER, DEFINED BY WHAT A QUBIT INDEX DENOTES

* **QEC — virtual qubits.** Indices are unplaced. `PhysCircuit.lean:52`: *"One physical operation
  over **VIRTUAL qubits** (unbounded `Nat` indices)"*; `LogicalCycle.lean:4`: *"cycles over virtual
  qubits. **NO hardware time anywhere**"*; `:38`: *"Allocation is free (infinite virtual qubits)"*.
* **System — hardware qubits.** Sites, finite, routed, scheduled in cycles.

⇒ The two layers are **not** merged. The apparent syscall overlap (`KStmt.request` vs
`SysOpKind.requestAncilla`) is the same word over two different index spaces.

⚠ **Resource at QEC is nonetheless PHYSICAL.** Virtual index space, physical cost model. The
QEC→System arrow is placement + scheduling, not "becoming physical".

---

## §2 WHAT THE FILE DECLARES

```
codes:                                  # STATIC. Nothing is allocated.
  Luck : 10000 x rotatedSurface(30)     # ⚠ the CONSTRUCTION, not "surface(30,30)" — §4.2
  M    :     1 x lp39                   # [[39,7,·]] — SEVEN logical qubits in ONE block

ancillas A : unbounded                  # one supply, never data, never declared per-use
```

Addressing is `<family>[block][logical]` — **always both indices**, even at `k=1`, because §4.3
shows the logical index alone can move the cost 3×.

Grounded in the tree: `CodeBlock {name, code, k, basis}` and `LogicalAddr {block, idx}`
(`BlockAddressing.lean:56,63`) are exactly this, with `wfAddr` (`idx < k`) and `wfStructural`
(injectivity) already decidable.

---

## §3 WHAT IS VERIFIED — the memory examples

Evaluated from the tree's own definitions.

| code | n | checks | **cx/round** | phys |
|---|---|---|---|---|
| `rotatedSurface 3` | 9 | 8 | 24 | 17 |
| `rotatedSurface 5` | 25 | 24 | 80 | 49 |
| `rotatedSurface 7` | 49 | 48 | 168 | 97 |
| Steane | 7 | 6 | 24 | 13 |
| `bb18` | 248 | 248 | **1488** | 496 |
| `lp16` | 2610 | 1890 | 18900 | 4500 |

**surface(d):** `n=d²`, `checks=d²−1`, `cx=4d(d−1)`, `phys=2d²−1` — reproduces the proved
`patchPhysQubits surface27 = 1457`.
**BB:** uniform weight-6 checks ⇒ `cx=6n`, `phys=2n`.

★ **The owner's BB-code point, confirmed:** one `extract` instruction, 62× different gate cost at
d=3 scale, determined *only* by stabilizer structure. It is **not** derivable from `(n,k,d)` — the
stabilizer group must be in the program and in the resource.

Cost model, proved (`ExtractionCount.lean`): per check, `1 prep + |supp| CNOT + 1 meas`, **one
ancilla per check**; `widthC_extractionBlocks` gives `n + |hx| + |hz|`, *"none hidden, none
double-counted"*.

---

## §4 THE FOUR REFUTATIONS

### 4.1 Ancilla count is NOT a function of operator weight *(Example 4)*

Predicted 5 ancillas (`w−1`, w=6) and 45 qubits for a d=3 surgery. **Actual: 1 ancilla, 28 qubits**
(`surface3_x_surgery`, target weight 3, `ancilla_hx = [[1],[1]]`).

Two correct in-tree constructions disagree for the same weight-3 operator:
`LPSurgeryAncilla`'s chain uses `w−1 = 2`; the surgery demo uses **1**. They trade ancilla count
against check weight and qubit degree.

⇒ `Θ(w)` and `O(|P|log³|P|)` are **bounds on families**, not functions. **The file must DECLARE its
ancilla system; the checker verifies it measures the target and preserves distance.** A derived
count is unsound.

### 4.2 `surface(3,3)` is ambiguous *(Example 4)*

`rotatedSurface 3` has **n=9**; `surfaceHGP 3` has **n=13**. Both distance-3 surface codes, 44%
apart. ⇒ `codes:` names the **construction**.

### 4.3 A gadget has NO fixed resource *(Example 5)*

`lp39`, one block, one distance, seven logical qubits:

| logical qubit | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| X-logical weight | 6 | 4 | 4 | 4 | 6 | 4 | **10** |
| chain ancillas | 5 | 3 | 3 | 3 | 5 | 3 | **9** |

**2.5× weight spread, 3× ancilla spread, only the logical index changing.** And
`T5e_lp39_identical_footprints` **proves** the shipped `surgeryPhysQubits` reports **78 for all
three** — the existing model is blind to it.

⇒ `spec gadget: resource {…}` cannot be constant. Operator weight becomes a **spec-language
primitive** resolved at the call site:

```
gadget measX(q):
  surgery anc A[0 .. wt(X[q]) - 2] rounds=r:
    measure X[q] -> c[0]
  spec: resource { anc_data: wt(X[q]) - 1, anc_check: wt(X[q]),
                   cx: sum_weights(merged(code(q), X[q])) }
```

`wt(·)`, `code(·)`, `sum_weights(merged(·))` — each computable from `codes:`.

### 4.4 The PPM resource does not determine the QEC resource *(Example 6)*

`twoToffoliPar` verified exactly as predicted: 14 stmts, 6 meas, 2 CCZ, 6 correct, width 12,
cwidth 6. But its six `Z̄⊗Z̄` surgeries have `w = w₁+w₂`, so on `lp39`:

* best layout — all weight-4: `w=8` → 7 ancillas each → **42**
* worst layout — via the weight-10: `w=16` → 15 ancillas each → **90**

⚠ **Same PPM program, >2× spread in QEC ancillas**, decided by the layout, which PPM does not record.

⇒ `REFACTOR_PLAN_LOWER_LAYERS.md` §3.4's `AnchoredVia (φ : P_src → P_tgt)` is **impossible for this
edge**. It must be `AnchoredVia (φ : Layout → P_ppm → P_qec)`.

---

## §5 THE SURGERY STEP — ancillas are shared, not per-merge

From 2510.08523 (high-rate surgery) and 2407.18393 (gauge-fixed surgery): **one ancilla system
serves many simultaneous logical measurements.** The gross code [[144,12,12]] gets **103 ancilla
qubits = 54 data + 49 check**, mono-layer, measuring **eight** distinct logical Paulis at fault
distance 12.

⇒ Ancillas attach to a **step**, not a merge. Hanging them off each merge over-counts up to 8×.

```
surgery anc A[0 .. 102] rounds=7:        # ONE shared system
  measure Z[M[0][0]] -> c[0]
  measure X[M[0][3]] -> c[1]
  ...                                     # up to 8 operators
```

★ **An ancilla system has two kinds of qubit** — the paper's `54 data + 49 check` split. Ancilla
*data* carries the deformation chain; ancilla *check* measures the new stabilizers. Both physical,
both counted. A flat `anc[i]` conflates them.

Regimes, for the record: CKBB `(2d−1)(|V₀|+|C₀|) > 2d²` · gauge-fixed `Θ(w)` · high-rate shared
`|A| = O(n)` for `Θ(k)` bits. Cross-code joint measurement needs two systems **plus a bridge** `B`
with gauge checks `U^B`.

---

## §6 OPEN, NEEDING THE OWNER

1. **One basis of extraction ancillas or two.** The tree counts both (`n+|hx|+|hz|`, giving
   `2d²−1`); Cain–Xu count one — *"assuming that the X- and Z-stabilizers are measured
   sequentially"* — giving `1.5d²−0.5`. **At d=27: 1457 vs 1093 per patch, ~25% of total qubit
   count**, and `patchPhysQubits surface27 = 1457` is a proved theorem published numbers ride on.
2. **Idle extraction.** Every idle patch extracts every round, so cost is `blocks × duration`. With
   10,000 blocks and 2 in surgery, idle outweighs active ~5000×. This makes **program duration a
   QEC-layer quantity**, not a System one.
3. **Cross-code merges** — legal via a bridge; should the parser demand an explicit bridge
   declaration rather than inferring one?
4. **Patches as a distinct sort**, so `q[…]` at QEC and `patch[…]` at System are *parse* errors.

## §7 NOT YET DONE

The gross-code 8-operator system and a cross-code bridge are **paper-only** — no in-tree object to
evaluate against. The `45`-qubit figure from an earlier draft of Example 3 was never verified and
is withdrawn. Examples 1, 2, 5 and 6 are evaluated; 4 is checked against proved theorems.
