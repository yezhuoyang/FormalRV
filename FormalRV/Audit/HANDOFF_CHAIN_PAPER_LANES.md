# HANDOFF — chain the three paper lanes (2026-09-03)

**The goal, verbatim from the owner:** chain the gadget specs parsed from `80_CainXu2026.prog`,
`70_Gidney2025.prog` and `60_GE2021.prog` into each program's top `outcomes` claim, **so that if
any gadget spec is wrong the final outcome is immediately wrong / unprovable.**

**Do not invent a new proof path.** The vanilla lane (`50_Shor.prog`) is closed end to end and
gated; every rule you need already exists and has a worked instance. The recipe is
[`Vanilla/CHAIN_METHOD.md`](Vanilla/CHAIN_METHOD.md); the per-lane status is
[`CHAIN_STATUS_PAPERS.md`](CHAIN_STATUS_PAPERS.md). Read both before writing a line of Lean.

---

## 0. The criterion, and how it is enforced

A lane is *chained* when the top theorem is proved **from the parsed callee rows through
composition rules**, so that editing any gadget's `spec { … }` text changes a parsed block inside
the theorem's dependency closure. A lane at 100 % rows proved is **not** chained if every row was
proved from its own circuit — a wrong callee spec would not break the caller.

Two gates enforce it, and both must be present for every lane:

| gate | asks | file |
|---|---|---|
| `#verify_clean T` | is `T` proved with no `sorry` / extra axiom? | `Verifier/ProofGate.lean` |
| `#chain_gate T cites [...] avoids [...]` | is every parsed block and callee row in `T`'s transitive closure, and is every legacy bypass **out** of it? | `Verifier/DepGate.lean` |

Find the lists with `#deps_of T on [...]` first, then pin them. Every name — positive **and**
negative — must resolve, so a renamed legacy theorem cannot make a negative silently vacuous.

★ Also pin the defect itself with `#chain_gate_rejects`, as CX-1 and CX-3 do:

```lean
#chain_gate_rejects <legacy row> cites [<the callee's parsed block>] avoids []
```

That line is a build-checked statement that the legacy theorem does **not** rest on the callee's
spec — i.e. exactly the thing the owner suspected. It fails the build the day it stops being true.

---

## 1. What is already done — reuse it, do not rebuild it

### Closed and gated in-tree (verified 2026-09-03, `lake build … ChainGate … SemanticProof`, 3858 jobs, exit 0)

| lane | top theorem | gate | numbers |
|---|---|---|---|
| Vanilla state row | `CorpusShorRow.Chain.shor_correct_via_chain` | `Vanilla/ChainGate.lean` §1 | 16 cited / 12 avoided |
| Vanilla `outcomes` row | `CorpusShorRow.ChainOutcomes.vanillaShor_outcomes_via_chain_at_blockCtx` | `Vanilla/ChainGate.lean` §2 | 25 / 15 |
| CainXu CX-1 | `qclaComputeInv_from_chain` | `CainXu2026/Semantic/ChainQclaGate.lean` | 15 / 5 |
| **CainXu CX-2** | `qclaInPlace_from_chain` | `CainXu2026/Semantic/ChainInPlaceGate.lean` | **27 / 9** |
| CainXu CX-3 | `qclaPieceAddC_from_chain` | `CainXu2026/Semantic/ChainPieceGate.lean` | **16 / 4** |
| **CainXu CX-4** | `qclaRunwayAddC_from_chain` | `CainXu2026/Semantic/ChainRunwayGate.lean` | **23 / 6** |

★★ **The `qcla` ladder is CHAINED AND GATED FOUR LEVELS DEEP** (2026-09-04,
`lake build …CainXu2026.SemanticProof`, 3753 jobs, exit 0):
`qclaRunwayAddC → qclaPieceAddC → qclaInPlace → {qclaInitG, qclaInitP, qclaCarry, qclaSumIn,
qclaNotB, qclaComputeInv} → {qclaCarryInv, qclaInitP, qclaInitG}`.
⚠⚠ **CX-2 was INERT until `ChainPiece` switched to it.** A statement-identical `_correct_via_chain`
twin adds ZERO depth while the caller still reads the legacy row; the ONE-identifier swap at
`ChainPiece.lean:313` is what carried the chain down — and it BROKE both gates above, which cited
`qclaInPlace_correct` as "the leaf row". Re-pin with `#deps_of`, and fix the gate files' PROSE too.

### The canonical rail — `QParamSpec/GateLocality.lean` (namespace `FormalRV.QParamSpec.CallFrame`)

`open FormalRV.QParamSpec.CallFrame` gets all of it. **This is the file to extend when a paper
lane needs a new general rule** — never an example-named file.

| §  | what | why it exists |
|---|---|---|
| §1 | `gIn P g`, `WindowLocal.ofGIn`, `gIn_mono`, `gIn_of_gWithin` | the locality predicate every `hloc` goes through; `ofGIn` gives BOTH halves of `WindowLocal` in one step |
| §2 | `gIn_ascGate`, `gIn_downGate`, `gIn_ccxLevel` / `gIn_cxLevel` / `gIn_xLevel` | a `.prog` `for` lowers to one of these, so a loop's locality is one lemma + wire arithmetic |
| §3 | `gateCom_ascGate_eq_foldl` (+ `_ccxLevel_` / `_cxLevel_` / `_xLevel_`) | ⚠ **a lowered `for` is written in TWO shapes and nothing said they were equal** — see §2 below |
| §4 | `CellStep.ofRow` | `ofCallCells` with the window fixed to the wires of `Lpre`, so `hW` disappears |
| §5 | `CellStep.ofFrame`, `CellStep.ofFrameGate` | a call that MISSES the cells is the identity on them — `ofCall` cannot express this; needed by every loop-over-disjoint-pieces row |

`gWithin_shift` deliberately stays in `Vanilla/ChainModMulMCP.lean`: `Gate.shift` is an
`Arithmetic/ModMult` definition and the rail sits under that layer.

### The lane-local pattern — `CainXu2026/Semantic/QclaLocality.lean`

★★★ **A paper gate's `gIn` is its `_wellTyped` proof with `< dim` abstracted to `P`.**
`Gate.WellTyped dim g` says every wire is `< dim`; `gIn P g` says every wire satisfies `P`. The
index arithmetic is identical, so each `*_gIn` takes exactly the three "band-fits" hypotheses
(`hbf`/`hzf`/`hxf`) its `_wellTyped` twin takes, and drops the distinctness bullets. Do the same
in the Gidney/GE lanes — do not re-derive index bounds.

⚠ A `*_off` lemma (e.g. `carryGate_off`) is the FRAME half only, at a hand-rolled index condition.
It cannot serve as `hloc`.

### Worked links, easiest first

1. **`CainXu2026/Semantic/ChainPiece.lean` (CX-3)** — ONE call, one `CellStep.ofRow`. Read this
   first; it is the minimal complete instance of the method.
2. **`CainXu2026/Semantic/ChainQcla.lean` (CX-1)** — three calls, `CellStep.seq` ×2, a riding band,
   and three arithmetic joins. Read this second.
3. `Vanilla/ChainCAddModN.lean` — windows with a frame (`step_caWin` / `step_cnWin`).
4. `Vanilla/ChainModMulConst.lean` — the loop rule `CellStep.range`.
5. `Vanilla/ChainOutcomes.lean` — the `outcomes` column, the only place probabilities appear.

---

## 2. ⚠⚠ THE STRUCTURAL BLOCKER — read this before planning any lane

> **A lane's top `outcomes` row is chainable only if EVERY gadget on the reachable call graph has
> a `spec` block.** A gadget with no spec has no row, so its callers can only be proved by
> unfolding its body — which is precisely the un-chained situation the criterion forbids (a gadget
> without a spec has nothing that can be wrong, so no caller's proof can depend on it).

| lane | reachable | NOSPEC | OPEN | chainable ladder today |
|---|---|---|---|---|
| Vanilla | 26 / 26 | **0** | 0 | CLOSED, gated |
| CainXu2026 | 51 / 64 | 29 (**12 blocking**) | 3 | CX-1 ✅ CX-2 ✅ CX-3 ✅ CX-4 ✅ — gated 4 deep; then NOSPEC (`cxLaRunwayAt`) |
| Gidney2025 | 51 / 54 | 25 (**23 blocking**) | 14 | `gLoop2 ← gLoop2Step`, `gUnloop2 ← gUnloop2Step` — nothing above |
| GE2021 | 34 / 36 | 13 (**0 blocking**) | 11 | ✅ holes filled 2026-09-04; 11 links to write |

⚠⚠ **THE RAW `NOSPEC` COUNT OVERSTATES THE WORK 2–6×.** A hole under a gadget that ALREADY HAS A
PROVED ROW blocks nothing — that row is a legitimate chain leaf. Only holes the chain must descend
through matter. Regenerate the honest number with
`PYTHONIOENCODING=utf-8 python scripts/survey_chain_blocking.py`.

Regenerate with `PYTHONIOENCODING=utf-8 python scripts/survey_chain_graph.py`.

**Therefore the next session's FIRST decision is not a proof — it is whether to fill the NOSPEC
holes in the owner's `.prog` artifacts.** Six of them already have the exact spec text in a
sibling paper, where the gadget body is byte-identical:

| gadget | text exists in |
|---|---|
| `powerProduct` | 70_Gidney2025, 60_GE2021 — ✅ parse-identical |
| `maskedPhaseFlips` | **60_GE2021 only** — ⚠ 70's body spaces differently |
| `cxCascade` | 70_Gidney2025 — ✅ but NON-BLOCKING in both targets |
| `copyWindowTo` | 60_GE2021 — ✅ same parse (60 parenthesises every argument; raw bytes differ) |
| `unaryQROMSegCoh` | ⚠⚠ **NOT a free copy** — 80 renames `ctrl`→`ctrlIdx` AND declares a different classical band (`c: cb + 2^d - 1` vs `c: dim`); it would not even parse |
| `cuccaroMAJ`, `relocAdder`, `cPrepConst` | 80_CainXu2026 — ✅ but all NON-BLOCKING in 60 |

⚠ **Two of these six claims did not hold** (checked 2026-09-04, whitespace- and paren-normalised).
Of the "six free copies": 3 are free AND blocking (all into 80), 1 is free but non-blocking, 1
needs real adaptation.

⚠ **These are the owner's artifacts and the `.qppm` / `.qec` / `.sysprog` layers are byte-checked
against them.** Adding a `spec` block changes the parse. ASK before editing, and when you do,
re-run the byte-identity checks (`qppmc progc --check`, the `.qec` emitter comparison) in the same
change.

**✅ GE2021's FOUR blocking holes were filled on 2026-09-04** (owner-approved), together with
`ctrl < cb` on `gModExpIdealLoaded` / `gMultiplyAddRwLoaded` / `gLaRwAtLoaded` / `gLaRunwayAt`.
`progc --check` = 22 byte-identical / 0 differ / 0 refused; the `.qppm` HAD to be regenerated
(`progc --write --force 60_GE2021` — it carries the spec columns, and recorded `gIdealIQFTRead`'s
`ensures` as literally `unspecified`); `.qec` and `.sysprog` are UNCHANGED.

⚠⚠⚠ **BUT THE LANE IS NOT UNBLOCKED.** `unaryQROMSegCoh` and `ge2021Unlookup` have `requires`
that is UNSATISFIABLE at the program's own instantiation — the elaborator forces `dim ≤ cb`
(`resolveRecArgs` rebases the program's surface `0` by the program's `q:` width, which here IS
`dim`), while both blocks carry `cb + w ≤ dim`. Both are therefore VACUOUSLY TRUE, and
`geSeg_correct` — which the census counts as PROVED and `#verify_clean` accepts — says nothing.
Root cause is one token: `program ge2021Ideal[q: dim, c: dim]`. `40_Lookup.prog:29` shows the
correct shape. **See `CHAIN_STATUS_PAPERS.md` §4 for the machine-checked refutations and the
minimal header fix.** ⭐ THE IQFT ARM (`gIdealIQFT ← gIdealIQFTRead`) IS NOT AFFECTED — neither
gadget declares a `c:` band nor measures — so it is the one GE2021 link that is chainable today.

---

## 3. Order of work

### A. CainXu — finish the ladder (no artifact edits needed)

* **CX-2** `qclaInPlace` ← ⚠ **EIGHT** statements (not six):
  `qclaInitG(n−1) ⨾ qclaInitP(n) ⨾ qclaCarry(n−1) ⨾ qclaSumIn(n−1) ⨾ qclaNotB(n−1) ⨾
  qclaInitP(n−2) ⨾ qclaComputeInv(n−1) ⨾ qclaNotB(n−1)`.
  The intermediate states and the arithmetic are worked out in `CHAIN_STATUS_PAPERS.md` §2.
  Everything it needs already exists: `carryAtB_congr_of_compl_sum` (`Basis/CarryTreeBasis.lean`
  §7 — *the carry cannot tell `v` from `¬s`*, Draper's trick), `ipW` / `testBit_ipW` /
  `testBit_ipW_ipW` (`QclaCarry` §45), and every locality lemma in `QclaLocality`.
  ⚠ **The legacy proof's own comment — "stage 7 cannot be tracked band by band, because
  `computeInvGate` is known only through `computeInv_cancels`, an equality of whole states" — is
  NO LONGER TRUE.** CX-1 supplies that row. New work: two callee writers (`qclaSumIn`,
  `qclaNotB`) and 8 × `CellStep.ofRow`.
* **CX-4** `qclaRunwayAddC` ← `qclaPieceAddC`: `CellStep.range` over the piece loop,
  `CellStep.ofFrame` for the trips `k ≠ p`, `CellStep.ofRow` at `k = p` citing CX-3. The caller's
  decoder yields exactly `pcCells` at piece `p`'s addresses, so `Lk` is `pcCells` with the value
  switched at `p`. `runwayCCell` / `runwayCGate` are in `QclaRunway.lean`.
* Then gate CX-2 and CX-4 the way CX-1 and CX-3 are gated, including the
  `#chain_gate_rejects <legacy> cites [<callee block>]` self-test.

### B. GE2021 — the shortest path to a chained TOP

Fill `gMultiplicationRwLoaded`, `ge2021UnlookPhaseup`, `powerProductRelease`, `gIdealIQFTRead`
(4 holes), then chain the spine bottom-up:
`ge2021Unlookup → gLaRunwayAt → gLaRwAtLoaded → gMultiplyAddRwLoaded → gMultiplicationRwLoaded →
gModExpIdealLoaded → ge2021Ideal`, then the `outcomes` row.
The 13 holes under `cosetPrepFromZero` also need filling — that is the program's FIRST call.

### C. Gidney2025 — the deepest

25 holes; 8 of them are the `gidneyAddNoCarry` family (the carry-free adder the memory calls "the
one gap"). `gLoop2 ← gLoop2Step` and `gUnloop2 ← gUnloop2Step` are chainable today by
`CellStep.range` and are the right warm-up.

### D. The top of every lane

The `outcomes` column is the only place probabilities appear. Follow `Vanilla/ChainOutcomes.lean`:
the parsed `outcomes` text decoded (never restated), the chained state row underneath, and the
per-term `hterm` from the chain. For the paper lanes the top rows are currently **hypotheses** in
`AllShorVersionsBornBound.lean`, `ShorSucceedsWithBoundedProbability.lean` and
`SpecSatImpliesShorFactors.lean` — they are consumed, not proved. Discharging them IS the goal.

---

## 4. Environment (costs hours if unknown)

* Build with `LEAN_NUM_THREADS=2 lake build …` (the lakefile explains the 8 GB / 2-worker caps).
* **Other sessions build this tree concurrently.** Four `lake build`s contending was normal on
  2026-09-03; a build can sit on the workspace lock for 30+ minutes. Check with PowerShell
  `Get-CimInstance Win32_Process -Filter "Name='lake.exe'"` — `tasklist | grep` in the Bash tool
  HANGS.
* `lake env lean -M 8000 --tstack 60000 <file>` type-checks without taking the build lock — use it
  to iterate. ⚠ It fails when another session has transiently deleted an olean; retry, do not
  debug. You still need one real `lake build` to produce the olean before a downstream file
  (e.g. a gate file) can import it.
* `git log -3` / `git status` before blaming your own change.
* Nothing in this work is committed.

---

## 5. The traps that actually cost time

All are in `CHAIN_METHOD.md` §6. The four newest:

* `exact WindowLocal.comp h₁ h₂` **mis-unifies** (the expected type fixes `π₁ := id`) —
  `have hc := …; exact hc`.
* `Gate.applyNat` is an unknown constant under `open FormalRV.Framework` alone — it needs
  `open FormalRV.BQAlgo`. Two files failed on exactly this line.
* `rw` cannot see through `underBinders de f [] c k`: the empty-list arm has not reduced. Name the
  reduced statement with `have h : … := hm` (defeq), then rewrite `h`. This bites at the end of
  every link.
* `omega` cannot do `qa + st*i = qa + st + st*(i−1)` — a product of two variables. Use
  `shift_index_up` / `shift_index_down` (`ChainQcla.lean` §6b), which are `ring`.
