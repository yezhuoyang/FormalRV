# THE QEC SURFACE — design, after six worked examples

**2026-08-22.** Design for the `.qec` source language, rewritten after every earlier version was
refuted by a worked example. Each section says which example forced it.

**Method, at the owner's instruction:** state the resource first from the papers or from the
formula, *then* evaluate the tree and compare. Six examples; **four predictions refuted**, and every
refutation changed the design.

---

## §1 THE LAYER, DEFINED BY WHAT A QUBIT INDEX DENOTES

* **QEC — virtual qubits.** Indices are unplaced. `PhysOp` in `FormalRV/QEC/Circuit/PhysCircuit.lean`: *"One physical operation
  over **VIRTUAL qubits** (unbounded `Nat` indices)"*; `FormalRV/QEC/Time/LogicalCycle.lean`: *"cycles over virtual
  qubits. **NO hardware time anywhere**"*; `:38`: *"Allocation is free (infinite virtual qubits)"*.
* **System — hardware qubits.** Sites, finite, routed, scheduled in cycles.

⇒ The two layers are **not** merged. The apparent syscall overlap (`QECStmt.request` vs
`SysOpKind.requestAncilla`) is the same word over two different index spaces.

**Resource at QEC is nonetheless PHYSICAL.** Virtual index space, physical cost model. The
QEC→System arrow is placement + scheduling, not "becoming physical".

---

## §2 WHAT THE FILE DECLARES

```
codes:                                  # STATIC. Nothing is allocated.
  Luck : 10000 x rotatedSurface(30)     # the CONSTRUCTION, not "surface(30,30)" — §4.2
  M    :     1 x lp39                   # [[39,7,·]] — SEVEN logical qubits in ONE block

ancillas A : unbounded                  # one supply, never data, never declared per-use
```

Addressing is `<family>[block][logical]` — **always both indices**, even at `k=1`, because §4.3
shows the logical index alone can move the cost 3×.

Grounded in the tree: `CodeBlock {name, code, k, basis}` and `LogicalAddr {block, idx}`
(`CodeBlock`, `LogicalAddr` in `FormalRV/QEC/BlockAddressing.lean`) are exactly this, with `wfAddr` (`idx < k`) and `wfStructural`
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

**The owner's BB-code point, confirmed:** one `extract` instruction, 62× different gate cost at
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

**Same PPM program, >2× spread in QEC ancillas**, decided by the layout, which PPM does not record.

⇒ `docs/history/refactoring/REFACTOR_PLAN_LOWER_LAYERS.md` §3.4's `AnchoredVia (φ : P_src → P_tgt)` is **impossible for this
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

**An ancilla system has two kinds of qubit** — the paper's `54 data + 49 check` split. Ancilla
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

---

# §8 THE LANGUAGE — CONSOLIDATED, AND THE PLAN IS `QEC_LANGUAGE_PLAN.md`

*2026-08-24. §1–§7 designed the `.qec` file as a flat list of surgeries. The language question —
loops, gadget calls, conditionals, a magic factory — is settled in **`QEC_LANGUAGE_PLAN.md`**, which
carries the full grammar, all 26 parse conditions, the Lean edit list in dependency order, the
fourteen example files with their complete text, and a nine-item WHAT STAYS UNCHECKED. This section
records only the two decisions a reader of §1–§7 needs, and the one that was got WRONG first.*

## 8.1 THE ONE DECISION: the reader must stop returning a LIST

`Parser.parseProgram` returns `List QECStmt` (`FormalRV/QParamQEC/ParserProgram.lean`) and `qec_def` binds
`QecBody := List QECStmt` (`FormalRV/QParamQEC/FromQec.lean`). **That single choice is what costs the
layer everything else.**

One layer down, `QECProg` — `skip | stmt | seq | forRange v lo hi body`
(`QECProg` in `FormalRV/QEC/Kernel/Syntax.lean`) — **already exists with its whole parametric resource column proved**:
`progCycles` `:144`, `progSyscalls` `:153`, `progMerges` `:162`, `progPPMs` `:172`, `progAllocs`
`:183`, `progFrees` `:192`, `progMagic` `:211`, `progSyscallLatency` `:202`, `progPeakTiles` `:238`
(a `maxOver`), `progFactoryTiles`, plus `progChecks` (`FormalRV/QEC/Kernel/Gadgets.lean`), `progDecodes` /
`progDecodeRounds` (`FormalRV/QEC/Kernel/DecodeColumn.lean`) and `progHeldTiles` / `progTransientTiles`
(`Semantics/SpaceColumn.lean:55` `:70`). The loop laws are proved with their guard exhibited:
`progCycles_forRange_uniform` `:298` over `sumOver_uniform` `:290`, against
`triangular_exact_vs_naive` `:343`, which shows the exact walk = 3 where `trips × body@0` = 0.

⇒ **Nothing here invents a resource model. It connects a surface to one that is built.**

## 8.2 THE CORRECTION: **ZERO** NEW CONSTRUCTORS, NOT THREE

**An earlier draft of this section said `QECProg` must gain `cond`, `ite` and `call`, mirroring
`PPMSymN`. That was wrong, and it is worth recording why, because the mirror argument is seductive.**

Two things refute it:

1. **The blast radius is not churn, it is VACUITY.** 28 exhaustive matchers and 5 structural
   theorems would need new arms — but `ShorD25.Column` (`FormalRV/QEC/Kernel/ShorD25.lean`) is a *structure* with
   fields `val`, `seq_add` and `loop_exact` and **nothing else**. A new `QECProg` arm leaves every
   `Column` instance in the tree **silently unconstrained on that arm**: the abstraction that makes
   the cost columns uniform is exactly what stops a new constructor from being forced to have a
   cost. A constructor no `Column` law mentions is a node that can cost anything.
2. **All three are already expressible**, using only arithmetic `IdxExpr.eval` has had since it was
   written:
   * **`call`** — nested one-trip `forRange`s. `sumOver s 1 f = f s` (`sumOver_zero` is `rfl` at
     `Resource.lean:281`), so `C.val env (.forRange p a (a+1) b) = C.val (Env.update env p (a.eval env)) b`.
     **The cost of a call IS the cost of the body with the formals bound** — no inliner, no fuel, no
     `substE`, and nothing that can silently return `[]`. Arguments are snapshotted in an outer
     layer of `#`-binders so capture is *structurally* impossible, not merely commented against.
   * **`if`** — a `forRange` with a 0/1 bound. `IdxExpr.sub` is `Nat` monus
     (`FormalRV.Symbolic.NExpr.eval` in `FormalRV/Core/Symbolic/NExpr.lean`), so `ltI x y = 1 - (1 - (y - x))` and `eqI x y = 1 - ((x-y)+(y-x))`
     are Iverson brackets in the existing algebra. `cost(if g: A) = g * cost(A)`, **exact**, not a
     ceiling. `if/else` is the pair `g` and `1-g`, which sum to 1.
   * **`when`** — `QECStmt.condMerge` **already exists** (`FormalRV/QEC/Kernel/Syntax.lean`) and
     `Resource.stmtMerges` has always had its arm ("a `condMerge` opens exactly ONE seam"). There
     was never a missing node; there was a missing *production*.

The `#`-prefixed binder is unwritable by construction: `#` opens a comment and `clean` strips it,
so no source line can name it and no user index can capture it — the same device as `.qppm`'s
`idxVar = "#i"`.

## 8.3 THE OTHER DECISION THAT MATTERS HERE: `alloc` HAS TWO FORMS

`alloc anc[lo,hi)` — the existing flat line — is unchanged and still emits **no** `QECStmt`.
`alloc anc[lo,hi):` **with a trailing colon and a block** is new, and emits `.alloc` … body … `.free`.

⇒ **The whole change is additive.** Examples 01–09 stay byte-identical, `cnotQec_length = 10` and
`cnotQec_shape` still hold by `rfl`, and `#guard (costOf djBody).allocs == 0`
(`FormalRV/QParamSpecQEC/Pins.lean`) still holds. The scoped form is what finally makes `allocs` a column
that can read something other than 0.

## 8.4 FOUR MEASURED DEFECTS THIS EXPOSES — none of them the language

1. **The QEC spec layer is outside the build graph.** `FormalRV/QEC.lean` imports neither
   `QParamSpecQEC.Spec`/`Pins` nor `QEC/Exercises/Corpus.lean`. Until `lake build FormalRV` reaches
   `Pins.lean`, **the entire `.qec` resource obligation is a document.** This is STEP 0 of the plan
   and comes before any grammar work.
2. **`merges` means two different things.** `QParamSpecQEC.Spec.stmtCost` prices a `mergeBatch` at
   `tgts.length`; `Resource.stmtMerges` prices it at `1` and `Resource.stmtPPMs` at `tgts.length`.
   The plan ships **both** columns and re-baselines `merges` to mean *seams*, which is what the
   routing monitor and `Audit` already use.
3. **`magic` discards its own count.** `stmtCost` counts the *statement*, not the `IdxExpr`, so
   `GE2021.qec`'s 378 separate `x1` lines and a single `syscall magic |T> x378` score the SAME.
   The corpus reads correctly only because the emitter hard-wires `x1`. Two columns —
   `magicDraws` and `magicStates` — separate them.
4. **Only 5 of `QECStmt`'s 11 arms have a production.** `request`, `release`, `alloc`, `free`,
   `condMerge` and `mergeBatch` are unreachable from the surface, so every shipped `.qec` merges
   without ever requesting a corridor. Example 22 is the file that takes it to 11.

## 8.5 THE EXAMPLE CURRICULUM — 14 files, 10 … 23

Full text in `QEC_LANGUAGE_PLAN.md` §4. 01–09 are untouched.

| file | the ONE thing it changes |
|---|---|
| `memory_parametric` | 01's round count becomes a parameter — and `extracts` reads 1 at both points, because **a statement tally cannot see a parameter** |
| `memory_loop` | one `r`-round extraction becomes `r` one-round extractions; `QECProg.nodes` = 4 at `r = 2` and at `r = 2²⁰` |
| `loop_seam` | the body opens and closes a seam; `ancTiles` scales, `peakTiles` does not |
| `gadget_call` | the body becomes a named gadget |
| `14_gadget_in_a_loop` | the call moves inside the loop — the shape every generated `.qec` should have had |
| `if_guard` | the call is guarded |
| `16_if_else` | an `else:` arm |
| `17_triangular` | the inner bound is the outer index — where `trips × body` prices the program at ZERO |
| `18_when_parity` | the seam's operator is chosen at run time (`condMerge`); `merges: 1`, not 2 |
| `19_merge_batch` | one seam, two products — the first file where `merges` and `ppms` differ |
| `20_factory_magic` | magic from a declared bank; `factoryTiles` does not scale with the loop |
| `21_magic_batched` | `x1` in a loop becomes `x(2*n)` at once — `magicDraws` 1, `magicStates` 6 and 10 |
| `22_corridor` | the corridor is requested and handed back; **all 11 `QECStmt` arms now have a production** |
| `23_wrong_resource_control` | ⭐ **must be RED** — identical to 11 but for one number |

⭐ 23 is the file that makes the other thirteen mean something. 01–09 carry no `resource` block at
all, so `specQECCostOK` is **vacuously true** on all nine; `resourceKeysPresent` is what makes that
visible, and no file here may be called checked without it.

## 8.6 WHAT STAYS UNCHECKED

Nine items, in `QEC_LANGUAGE_PLAN.md` §6. The three a reader of §1–§7 must carry forward:

* **Arithmetic checks under loops are EVALUATION at the declared witness points**, which is
  `O(trips)`. A `.qec` at RSA parameters is structurally checked only at toy points. Two distinct
  points are a parse condition; that blunts it, it does not remove it.
* **Ancilla widths are still declared, never derived.** `mergeWt`/`mergeAncData`/`mergeAncCheck` are
  proved and still have no non-pin consumer, and two conventions (`w−1` hand-written,
  `(operands−1) × 29` generated) coexist in one corpus with nothing comparing either to a model.
* **"Any `.qppm` compiles" is FALSE on two named axes.** `GExpr.idx` (array-valued parameters) has
  no `IdxExpr` image, and `GPred.testBit` does not transport until Milestone B. The translation
  refuses both **by name** rather than approximating.
